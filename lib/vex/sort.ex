defmodule Vex.Sort do
  @moduledoc false
  # Value types of the verified subset and their SMT-LIB encoding.
  #
  #   :int | :bool | :range | {:struct, module} | {:list, sort} | :any
  #
  # A struct is an SMT datatype with one constructor, `|%Mod|`, and a selector
  # `|Mod.field|` per field in sorted order (see `Vex.Structs`).
  #
  # A range is the SMT record `(rng first last step)`. Ranges are scalars
  # only: lists of ranges are not supported, so every range value that
  # reaches the solver is known to have a non-zero step.
  #
  # `:any` only appears as the element type of a list literal whose element
  # type is not known yet (e.g. `[]`). Its SMT term carries a placeholder that
  # `cast/3` replaces once the type is known. Leftover placeholders are grounded
  # to `Int`, which is harmless because nothing constrains those elements.

  @any "%ANY%"

  def any_placeholder, do: @any

  def smt(:int), do: "Int"
  def smt(:bool), do: "Bool"
  def smt(:range), do: "Rng"
  def smt({:struct, m}), do: "|#{inspect(m)}|"
  def smt({:list, s}), do: "(Lst #{smt(s)})"
  def smt(:any), do: @any

  def unify(s, s), do: {:ok, s}
  def unify(:any, s), do: {:ok, s}
  def unify(s, :any), do: {:ok, s}

  def unify({:list, a}, {:list, b}) do
    with {:ok, s} <- unify(a, b), do: {:ok, {:list, s}}
  end

  def unify(_, _), do: :error

  @doc "Rewrites a term of sort `from` so that it has the more specific sort `to`."
  def cast(term, from, to) do
    case binding(from, to) do
      nil -> term
      s -> String.replace(term, @any, smt(s))
    end
  end

  defp binding(:any, :any), do: nil
  defp binding(:any, to), do: to
  defp binding({:list, a}, {:list, b}), do: binding(a, b)
  defp binding(_, _), do: nil

  def ground(:any), do: :int
  def ground({:list, s}), do: {:list, ground(s)}
  def ground(s), do: s

  def structs({:struct, m}), do: [m]
  def structs({:list, s}), do: structs(s)
  def structs(_), do: []

  def contains_range?(:range), do: true
  def contains_range?({:list, s}), do: contains_range?(s)
  def contains_range?(_), do: false

  def ground_term(term), do: String.replace(term, @any, "Int")

  def show(:int), do: "integer"
  def show(:bool), do: "boolean"
  def show(:range), do: "range"
  def show({:struct, m}), do: "%#{inspect(m)}{}"
  def show(:any), do: "term"
  def show({:list, s}), do: "[#{show(s)}]"

  @doc "Maps a typespec AST to a sort, or nil when it is outside the subset."
  def from_type({:"::", _, [{name, _, ctx}, type]}) when is_atom(name) and is_atom(ctx),
    do: from_type(type)

  def from_type({t, _, args})
      when t in [:integer, :non_neg_integer, :pos_integer, :neg_integer] and args in [[], nil],
      do: :int

  def from_type(n) when is_integer(n), do: :int
  def from_type({:-, _, [n]}) when is_integer(n), do: :int
  def from_type({:.., _, [_, _]}), do: :int
  def from_type({:boolean, _, args}) when args in [[], nil], do: :bool
  def from_type(b) when is_boolean(b), do: :bool

  def from_type({{:., _, [Range, :t]}, _, args}) when args in [[], nil], do: :range

  # `Mod.t()` is a struct type only if Mod defines a struct (not `String.t()`).
  def from_type({{:., _, [m, :t]}, _, args}) when is_atom(m) and args in [[], nil] do
    if Code.ensure_loaded?(m) and function_exported?(m, :__struct__, 0), do: {:struct, m}
  end

  def from_type({:%, _, [Range, _]}), do: :range
  def from_type({:%, _, [m, {:%{}, _, _}]}) when is_atom(m), do: {:struct, m}

  def from_type([]), do: {:list, :any}
  def from_type({:list, _, args}) when args in [[], nil], do: {:list, :any}
  def from_type([t]), do: list_of(t)
  def from_type({l, _, [t]}) when l in [:list, :nonempty_list], do: list_of(t)
  def from_type(_), do: nil

  defp list_of(t) do
    case from_type(t) do
      nil -> nil
      :range -> nil
      s -> {:list, s}
    end
  end
end
