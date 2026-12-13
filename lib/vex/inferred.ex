defmodule Vex.Inferred do
  @moduledoc false
  # The types Elixir's set-theoretic type checker inferred for a module's
  # public functions, as typespec-like AST (`integer()`, `:a or :b`,
  # `dynamic({:ok, integer()})`), read back with `Module.Types.Descr`.
  #
  # They come from the "ExCk" chunk of the module's .beam file. Its format
  # (`:elixir_checker_v8`) and `Module.Types.Descr` are internal to Elixir,
  # so anything unexpected yields no types rather than an error. Modules
  # compiled in memory (such as those defined in .exs files) have no .beam
  # and no inferred types.
  #
  # Vex uses these only to pick the SMT sort of a parameter or result that
  # has no @spec, guard or pattern to go by. It never assumes the finer
  # facts in them (which atoms, which integers): inference describes what
  # the code can handle, and `dynamic()` parts are not guarantees.

  @version :elixir_checker_v8

  @doc "Returns `%{{name, arity} => %{params: [type_ast], result: type_ast}}`."
  def types(mod) do
    key = {__MODULE__, mod, Code.ensure_loaded?(mod) && mod.module_info(:md5)}

    case Process.get(key) do
      nil -> tap(load(mod), &Process.put(key, &1))
      cached -> cached
    end
  end

  @doc "The inferred type of parameter `i` (from 0) of `name/arity`, or nil."
  def param(mod, name, arity, i) do
    case types(mod)[{name, arity}] do
      %{params: ps} -> Enum.at(ps, i)
      nil -> nil
    end
  end

  @doc "The inferred result type of `name/arity`, or nil."
  def result(mod, name, arity) do
    case types(mod)[{name, arity}] do
      %{result: r} -> r
      nil -> nil
    end
  end

  defp load(mod) do
    descr = Module.Types.Descr

    with path when is_list(path) and path != [] <- :code.which(mod),
         {:ok, {_, [{~c"ExCk", bin}]}} <- :beam_lib.chunks(path, [~c"ExCk"]),
         {@version, %{exports: exports}} <- :erlang.binary_to_term(bin),
         true <- Code.ensure_loaded?(descr) and function_exported?(descr, :to_quoted, 1) do
      for {{f, a}, %{sig: {:infer, domain, clauses}}} <- exports, into: %{} do
        args = Enum.map(clauses, &elem(&1, 0))

        params =
          case domain do
            nil when a == 0 -> []
            nil -> Enum.zip_with(args, &Enum.reduce(&1, fn d, acc -> descr.union(acc, d) end))
            domain -> domain
          end

        result = clauses |> Enum.map(&elem(&1, 1)) |> Enum.reduce(&descr.union(&2, &1))
        {{f, a}, %{params: Enum.map(params, &descr.to_quoted/1), result: descr.to_quoted(result)}}
      end
    else
      _ -> %{}
    end
  rescue
    _ -> %{}
  catch
    _, _ -> %{}
  end
end
