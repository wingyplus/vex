defmodule Vex.Structs do
  @moduledoc false
  # Field names, field sorts and defaults of a struct module.
  #
  # Field types come from the struct's `@type t :: %__MODULE__{...}`: recorded
  # at compile time when the struct module uses Vex (`__vex_types__/0`), else
  # read from its .beam file with `Code.Typespec.fetch_types/1`.

  alias Vex.Sort

  @doc "Returns `{:ok, %{module:, fields: [{name, sort}], defaults: map}}` or `{:error, reason}`."
  def info(mod) do
    with :ok <- loaded(mod) do
      key = {__MODULE__, mod, mod.module_info(:md5)}

      case Process.get(key) do
        nil -> tap(load(mod), &Process.put(key, &1))
        cached -> cached
      end
    end
  end

  @doc "SMT name of the constructor and of a field selector."
  def ctor(mod), do: "|%#{inspect(mod)}|"
  def selector(mod, field), do: "|#{inspect(mod)}.#{field}|"

  @doc "SMT `declare-datatypes` for one struct."
  def declaration(%{module: mod, fields: fields}) do
    sels = Enum.map_join(fields, "", fn {f, s} -> " (#{selector(mod, f)} #{Sort.smt(s)})" end)
    "(declare-datatypes ((#{Sort.smt({:struct, mod})} 0)) (((#{ctor(mod)}#{sels}))))\n"
  end

  defp loaded(mod) do
    cond do
      not match?({:module, _}, Code.ensure_loaded(mod)) ->
        {:error, "#{inspect(mod)} is not available"}

      not function_exported?(mod, :__struct__, 0) ->
        {:error, "#{inspect(mod)} is not a struct"}

      true ->
        :ok
    end
  end

  defp load(mod) do
    defaults = mod.__struct__() |> Map.from_struct()

    with {:ok, type} <- struct_type(mod),
         {:ok, fields} <- field_sorts(mod, type, defaults |> Map.keys() |> Enum.sort()) do
      {:ok, %{module: mod, fields: fields, defaults: defaults}}
    end
  end

  defp struct_type(mod) do
    own = if function_exported?(mod, :__vex_types__, 0), do: mod.__vex_types__()[:t]

    cond do
      own ->
        {:ok, own}

      match?({:ok, _}, Code.Typespec.fetch_types(mod)) ->
        {:ok, types} = Code.Typespec.fetch_types(mod)

        Enum.find_value(types, {:error, "%#{inspect(mod)}{} has no `@type t`"}, fn
          {:type, {:t, _, []} = t} ->
            {:"::", _, [_, body]} = Code.Typespec.type_to_quoted(t)
            {:ok, body}

          _ ->
            nil
        end)

      true ->
        {:error, "cannot read the field types of %#{inspect(mod)}{}; add `@type t` and `use Vex`"}
    end
  end

  defp field_sorts(mod, {:%, _, [mod, {:%{}, _, kv}]}, names) do
    Enum.reduce_while(names, {:ok, []}, fn name, {:ok, acc} ->
      sort =
        with {:ok, type} <- Keyword.fetch(kv, name), do: Sort.from_type(type), else: (_ -> nil)

      cond do
        sort == nil ->
          {:halt, {:error, "field `#{name}` of %#{inspect(mod)}{} has a type outside the subset"}}

        Sort.ground(sort) != sort ->
          {:halt, {:error, "field `#{name}` of %#{inspect(mod)}{} needs a known element type"}}

        Sort.contains_range?(sort) ->
          {:halt,
           {:error, "field `#{name}` of %#{inspect(mod)}{} is a range, which is not supported"}}

        mod in Sort.structs(sort) ->
          {:halt, {:error, "%#{inspect(mod)}{} refers to itself, which is not supported"}}

        true ->
          {:cont, {:ok, acc ++ [{name, sort}]}}
      end
    end)
  end

  defp field_sorts(mod, _type, _names),
    do: {:error, "`@type t` of #{inspect(mod)} is not a `%#{inspect(mod)}{...}` struct type"}
end
