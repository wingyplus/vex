defmodule Vex.Sort do
  @moduledoc false
  # Value types of the verified subset and their SMT-LIB encoding.
  #
  #   :int | :bool | :atom | :range | {:struct, module} | {:list, sort}
  #   | {:tuple, [sort]} | {:union, [sort]} | :any
  #
  # * Atoms are the uninterpreted SMT sort `Atom`; each atom literal is a
  #   distinct constant (`|:ok|`, `|nil|`). Booleans stay `Bool`.
  # * A tuple is a datatype with one constructor per shape.
  # * A union is a datatype with one constructor per member, e.g.
  #   `{:ok, integer()} | :error` is `{:union, [:atom, {:tuple, [:atom, :int]}]}`.
  #   Members are never unions themselves, and are kept sorted.
  # * A map with fixed atom keys, `{:rec, [{key, sort}]}` (keys sorted), is a
  #   datatype like a tuple. `%{}` is `{:rec, []}`, which also converts to
  #   any dynamic map (see `cast/3`).
  # * A dynamic map `%{k => v}`, `{:dmap, k, v}`, is an SMT array from keys to
  #   `(Opt v)`: `none` for a missing key. Equal maps are equal arrays.
  # * A struct is a datatype with one constructor, `|%Mod|`, and a selector
  #   `|Mod.field|` per field in sorted order (see `Vex.Structs`).
  # * A range is the SMT record `(rng first last step)`. Ranges are scalars
  #   only: lists, tuples and unions of ranges are not supported, so every
  #   range value that reaches the solver has its non-zero step asserted.
  # * `:any` only appears as the element type of a list literal whose element
  #   type is not known yet (e.g. `[]`). Its SMT term carries a placeholder
  #   that `cast/3` replaces once the type is known. Leftover placeholders are
  #   grounded to `Int`, which is harmless because nothing constrains them.
  #
  # Every datatype whose SMT name is produced is recorded with `note/1`, so the
  # translator knows which ones to declare.

  @any "%ANY%"

  def any_placeholder, do: @any

  def smt(:int), do: "Int"
  def smt(:bool), do: "Bool"
  def smt(:atom), do: "Atom"
  def smt(:range), do: "Rng"
  def smt({:list, s}), do: "(Lst #{smt(s)})"
  def smt(:any), do: @any
  def smt({:struct, m} = s), do: note(s, "|#{inspect(m)}|")
  def smt({:tuple, ss} = s), do: note(s, "|{#{Enum.map_join(ss, " ", &mangle/1)}}|")
  def smt({:union, ss} = s), do: note(s, "|<#{Enum.map_join(ss, " or ", &mangle/1)}>|")

  def smt({:rec, fs} = s),
    do: note(s, "|%{#{Enum.map_join(fs, ", ", fn {k, v} -> "#{key(k)}: #{mangle(v)}" end)}}|")

  def smt({:dmap, k, v}), do: "(Array #{smt(k)} (Opt #{smt(v)}))"

  defp key(k), do: k |> Atom.to_string() |> String.replace("|", "")

  # Quoted symbols cannot nest, so inner names lose their quotes.
  defp mangle(s), do: String.replace(smt(s), "|", "")

  @notes :vex_sort_notes

  defp note(sort, name) do
    if set = Process.get(@notes), do: Process.put(@notes, MapSet.put(set, sort))
    name
  end

  @doc "Starts recording the datatypes used, runs `fun`, returns `{result, sorts}`."
  def recording(fun) do
    previous = Process.put(@notes, MapSet.new())

    try do
      result = fun.()
      {result, Process.get(@notes)}
    after
      if previous, do: Process.put(@notes, previous), else: Process.delete(@notes)
    end
  end

  # -- names -------------------------------------------------------------------

  def atom_const(a), do: note({:atom_lit, a}, "|#{String.replace(inspect(a), "|", "")}|")

  def tuple_ctor(t), do: "|mk #{mangle(t)}|"
  def tuple_sel(t, i), do: "|#{i} #{mangle(t)}|"
  def union_ctor(u, m), do: "|in #{mangle(u)} #{mangle(m)}|"
  def union_sel(u, m), do: "|of #{mangle(u)} #{mangle(m)}|"
  def is(ctor, t), do: "((_ is #{ctor}) #{t})"
  def rec_ctor(r), do: "|mk #{mangle(r)}|"
  def rec_sel(r, k), do: "|.#{key(k)} #{mangle(r)}|"

  @doc "The empty dynamic map of a sort."
  def empty_dmap({:dmap, _, v} = d), do: "((as const #{smt(d)}) #{none(v)})"
  def none(v), do: "(as none (Opt #{smt(v)}))"

  @other_atom "|atom other|"

  @doc """
  `declare-datatypes` for `Atom`: one constructor per atom literal the query
  uses, and one for every other atom (so atom values are not limited to them).
  """
  def atom_declaration(atoms) do
    ctors = Enum.map_join(atoms, "", &" (#{atom_const(&1)})")
    "(declare-datatypes ((Atom 0)) ((#{ctors} (#{@other_atom} (|atom id| Int)))))\n"
  end

  def other_atom, do: @other_atom

  @doc "`declare-datatypes` for a tuple or union sort."
  def declaration({:tuple, ss} = t) do
    sels =
      ss
      |> Enum.with_index()
      |> Enum.map_join("", fn {s, i} -> " (#{tuple_sel(t, i)} #{smt(s)})" end)

    "(declare-datatypes ((#{smt(t)} 0)) (((#{tuple_ctor(t)}#{sels}))))\n"
  end

  def declaration({:rec, fs} = r) do
    sels = Enum.map_join(fs, "", fn {k, s} -> " (#{rec_sel(r, k)} #{smt(s)})" end)
    "(declare-datatypes ((#{smt(r)} 0)) (((#{rec_ctor(r)}#{sels}))))\n"
  end

  def declaration({:union, ms} = u) do
    ctors =
      Enum.map_join(ms, " ", fn m -> "(#{union_ctor(u, m)} (#{union_sel(u, m)} #{smt(m)}))" end)

    "(declare-datatypes ((#{smt(u)} 0)) ((#{ctors})))\n"
  end

  @doc "The sorts a compound sort is built from (struct fields aside)."
  def children({:list, s}), do: [s]
  def children({:tuple, ss}), do: ss
  def children({:union, ms}), do: ms
  def children({:rec, fs}), do: Enum.map(fs, &elem(&1, 1))
  def children({:dmap, k, v}), do: [k, v]
  def children(_), do: []

  # -- relations ---------------------------------------------------------------

  def members({:union, ms}), do: ms
  def members(s), do: [s]

  @doc "The union of some sorts, normalized (flat, merged, sorted)."
  def union(sorts) do
    merged =
      sorts
      |> Enum.flat_map(&members/1)
      |> Enum.reduce([], fn m, acc ->
        case Enum.find_index(acc, &match?({:ok, _}, unify(&1, m))) do
          nil -> acc ++ [m]
          i -> List.update_at(acc, i, fn n -> elem(unify(n, m), 1) end)
        end
      end)
      |> Enum.sort()

    case merged do
      [one] -> one
      many -> {:union, many}
    end
  end

  @doc "Exact match, up to unknown list element types."
  def unify(s, s), do: {:ok, s}
  def unify(:any, s), do: {:ok, s}
  def unify(s, :any), do: {:ok, s}

  def unify({:list, a}, {:list, b}) do
    with {:ok, s} <- inner(a, b), do: {:ok, {:list, s}}
  end

  def unify({:tuple, a}, {:tuple, b}) when length(a) == length(b) do
    Enum.zip(a, b)
    |> Enum.reduce_while({:ok, []}, fn {x, y}, {:ok, acc} ->
      case inner(x, y) do
        {:ok, s} -> {:cont, {:ok, acc ++ [s]}}
        :error -> {:halt, :error}
      end
    end)
    |> case do
      {:ok, ss} -> {:ok, {:tuple, ss}}
      :error -> :error
    end
  end

  def unify({:rec, a}, {:rec, b}) do
    if Keyword.keys(a) == Keyword.keys(b) do
      with {:ok, {:tuple, ss}} <- unify({:tuple, Keyword.values(a)}, {:tuple, Keyword.values(b)}),
           do: {:ok, {:rec, Enum.zip(Keyword.keys(a), ss)}}
    else
      :error
    end
  end

  # `%{}` is also an empty dynamic map.
  def unify({:rec, []}, {:dmap, _, _} = d), do: {:ok, d}
  def unify({:dmap, _, _} = d, {:rec, []}), do: {:ok, d}

  def unify({:dmap, k1, v1}, {:dmap, k2, v2}) do
    with {:ok, k} <- inner(k1, k2), {:ok, v} <- inner(v1, v2), do: {:ok, {:dmap, k, v}}
  end

  def unify({:union, a}, {:union, b}) when length(a) == length(b) do
    u = union(a ++ b)
    if length(members(u)) == length(a), do: {:ok, u}, else: :error
  end

  def unify(_, _), do: :error

  # Inside a list, tuple or map, `%{}` stays a map with no keys: `cast/3` can
  # only turn a whole term into an empty dynamic map, not one inside it.
  defp inner({:rec, []}, {:dmap, _, _}), do: :error
  defp inner({:dmap, _, _}, {:rec, []}), do: :error
  defp inner(a, b), do: unify(a, b)

  @doc "The smallest sort containing both: their union when they differ."
  def join(a, b) do
    case unify(a, b) do
      {:ok, s} -> s
      :error -> union([a, b])
    end
  end

  @doc "Whether every value of `a` is a value of `b`."
  def subsort?(a, b), do: Enum.all?(members(a), &(member_for(&1, b) != nil))

  @doc "The member of `to` that a non-union sort `s` belongs to, or nil."
  def member_for(s, to), do: Enum.find(members(to), &(unify(s, &1) == {:ok, &1}))

  # -- placeholders --------------------------------------------------------------

  @doc "Rewrites a term of sort `from` so that it has the more specific sort `to`."
  def cast(_term, {:rec, []}, {:dmap, _, _} = to), do: empty_dmap(to)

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
  def ground({:tuple, ss}), do: {:tuple, Enum.map(ss, &ground/1)}
  def ground({:union, ms}), do: union(Enum.map(ms, &ground/1))
  def ground({:rec, fs}), do: {:rec, Enum.map(fs, fn {k, s} -> {k, ground(s)} end)}
  def ground({:dmap, k, v}), do: {:dmap, ground(k), ground(v)}
  def ground(s), do: s

  def ground_term(term), do: String.replace(term, @any, "Int")

  def structs({:struct, m}), do: [m]
  def structs(s), do: s |> children() |> Enum.flat_map(&structs/1)

  def contains_range?(:range), do: true
  def contains_range?(s), do: s |> children() |> Enum.any?(&contains_range?/1)

  def show(:int), do: "integer"
  def show(:bool), do: "boolean"
  def show(:atom), do: "atom"
  def show(:range), do: "range"
  def show({:struct, m}), do: "%#{inspect(m)}{}"
  def show(:any), do: "term"
  def show({:list, s}), do: "[#{show(s)}]"
  def show({:tuple, ss}), do: "{#{Enum.map_join(ss, ", ", &show/1)}}"
  def show({:union, ms}), do: Enum.map_join(ms, " | ", &show/1)
  def show({:rec, fs}), do: "%{#{Enum.map_join(fs, ", ", fn {k, s} -> "#{k}: #{show(s)}" end)}}"
  def show({:dmap, k, v}), do: "%{#{show(k)} => #{show(v)}}"

  # -- typespecs -----------------------------------------------------------------

  @doc """
  Maps a typespec AST to a sort, or nil when it is outside the subset. Also
  reads the `Module.Types.Descr.to_quoted/1` form of Elixir's inferred types
  (`a or b`, `dynamic(t)`, `empty_list()`, `non_empty_list(t, _)`).
  """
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
  # `atom()` includes `true` and `false`.
  def from_type({:atom, _, args}) when args in [[], nil], do: {:union, [:atom, :bool]}
  def from_type(a) when is_atom(a), do: :atom

  def from_type({{:., _, [Range, :t]}, _, args}) when args in [[], nil], do: :range

  # `Mod.t()` is a struct type only if Mod defines a struct (not `String.t()`).
  def from_type({{:., _, [m, :t]}, _, args}) when is_atom(m) and args in [[], nil] do
    if Code.ensure_loaded?(m) and function_exported?(m, :__struct__, 0), do: {:struct, m}
  end

  def from_type({:%, _, [Range, _]}), do: :range
  def from_type({:%, _, [m, {:%{}, _, _}]}) when is_atom(m), do: {:struct, m}

  # `%{a: t}` and `%{required(:a) => t}` have fixed keys; `%{k => v}` and
  # `%{optional(k) => v}` with a key type are dynamic maps.
  def from_type({:%{}, _, kv}) when is_list(kv) do
    fields =
      Enum.map(kv, fn
        {k, t} when is_atom(k) -> {k, t}
        {{:required, _, [k]}, t} when is_atom(k) -> {k, t}
        _ -> nil
      end)

    cond do
      # A struct written as a map (inference prints them so): not a plain map.
      Enum.any?(fields, &match?({:__struct__, _}, &1)) ->
        nil

      nil not in fields ->
        sorts = Enum.map(fields, fn {k, t} -> {k, from_type(t)} end)

        if Enum.any?(sorts, fn {_, s} -> s == nil or contains_range?(s) end),
          do: nil,
          else: {:rec, sorts |> Enum.map(fn {k, s} -> {k, ground(s)} end) |> Enum.sort()}

      match?([{_, _}], kv) ->
        [{k, v}] = kv
        k = with {:optional, _, [k]} <- k, do: k

        with ks when ks != nil <- from_type(k),
             vs when vs != nil <- from_type(v),
             false <- contains_range?(ks) or contains_range?(vs) do
          {:dmap, ground(ks), ground(vs)}
        else
          _ -> nil
        end

      true ->
        nil
    end
  end

  def from_type([]), do: {:list, :any}
  def from_type({:empty_list, _, args}) when args in [[], nil], do: {:list, :any}
  def from_type({:list, _, args}) when args in [[], nil], do: {:list, :any}
  def from_type([t]), do: list_of(t)
  def from_type({l, _, [t]}) when l in [:list, :nonempty_list], do: list_of(t)
  def from_type({:non_empty_list, _, [t | _]}), do: list_of(t)

  def from_type({:dynamic, _, [t]}), do: from_type(t)

  def from_type({op, _, [a, b]}) when op in [:|, :or] do
    with sa when sa != nil <- from_type(a), sb when sb != nil <- from_type(b) do
      if contains_range?(sa) or contains_range?(sb), do: nil, else: join(sa, sb)
    end
  end

  def from_type({a, b}), do: tuple_of([a, b])
  def from_type({:{}, _, elems}) when is_list(elems), do: tuple_of(elems)
  def from_type(_), do: nil

  defp list_of(t) do
    case from_type(t) do
      nil -> nil
      s -> if contains_range?(s), do: nil, else: {:list, s}
    end
  end

  defp tuple_of(elems) do
    sorts = Enum.map(elems, &from_type/1)

    if nil in sorts or Enum.any?(sorts, &contains_range?/1),
      do: nil,
      else: {:tuple, Enum.map(sorts, &ground/1)}
  end

  @doc """
  An SMT condition that a value `t` of sort `sort` has the typespec `type`,
  beyond what the sort says: which atoms, which union member. Returns
  `{condition, atoms_used}`; `"true"` when the sort says it all.
  """
  def type_pred(t, sort, type) do
    {pred, atoms} = do_pred(t, sort, type)
    {pred, Enum.uniq(atoms)}
  end

  defp do_pred(t, sort, {:"::", _, [{_, _, ctx}, type]}) when is_atom(ctx),
    do: do_pred(t, sort, type)

  defp do_pred(t, sort, {:dynamic, _, [type]}), do: do_pred(t, sort, type)

  defp do_pred(t, sort, {op, _, [_, _]} = type) when op in [:|, :or] do
    alternatives(type) |> preds_any(t, sort)
  end

  defp do_pred(t, sort, type) do
    case sort do
      {:union, _} -> preds_any([type], t, sort)
      _ -> single_pred(t, sort, type)
    end
  end

  defp single_pred(t, :atom, a) when is_atom(a) and not is_boolean(a),
    do: {"(= #{t} #{atom_const(a)})", [a]}

  defp single_pred(t, :bool, b) when is_boolean(b), do: {"(= #{t} #{b})", []}

  defp single_pred(t, :int, type) do
    case type do
      {:non_neg_integer, _, a} when a in [[], nil] -> {"(>= #{t} 0)", []}
      {:pos_integer, _, a} when a in [[], nil] -> {"(> #{t} 0)", []}
      {:neg_integer, _, a} when a in [[], nil] -> {"(< #{t} 0)", []}
      n when is_integer(n) -> {"(= #{t} #{int(n)})", []}
      {:-, _, [n]} when is_integer(n) -> {"(= #{t} #{int(-n)})", []}
      {:.., _, [a, b]} -> {"(and (<= #{int(a)} #{t}) (<= #{t} #{int(b)}))", []}
      _ -> {"true", []}
    end
  end

  defp single_pred(t, {:tuple, ss} = ts, type) do
    elems =
      case type do
        {a, b} -> [a, b]
        {:{}, _, es} when is_list(es) -> es
        _ -> nil
      end

    if elems && length(elems) == length(ss) do
      {preds, atoms} =
        [ss, elems, 0..(length(ss) - 1)//1]
        |> Enum.zip()
        |> Enum.map(fn {s, e, i} -> do_pred("(#{tuple_sel(ts, i)} #{t})", s, e) end)
        |> Enum.unzip()

      {and_(preds), List.flatten(atoms)}
    else
      {"true", []}
    end
  end

  defp single_pred(_t, _sort, _type), do: {"true", []}

  defp preds_any(types, t, sort) do
    results =
      Enum.map(types, fn type ->
        case from_type(type) do
          nil ->
            {"true", []}

          ts ->
            case {sort, member_for(ground(ts), sort)} do
              {_, nil} ->
                {"true", []}

              {{:union, _}, m} ->
                {p, a} = do_pred("(#{union_sel(sort, m)} #{t})", m, type)
                {"(and #{is(union_ctor(sort, m), t)} #{p})", a}

              {_, _} ->
                do_pred(t, sort, type)
            end
        end
      end)

    if Enum.any?(results, &(elem(&1, 0) == "true")),
      do: {"true", []},
      else: {or_(Enum.map(results, &elem(&1, 0))), Enum.flat_map(results, &elem(&1, 1))}
  end

  defp int({:-, _, [n]}), do: int(-n)
  defp int(n) when n < 0, do: "(- #{-n})"
  defp int(n), do: Integer.to_string(n)

  defp alternatives({op, _, [a, b]}) when op in [:|, :or], do: alternatives(a) ++ alternatives(b)
  defp alternatives({:dynamic, _, [t]}), do: alternatives(t)
  defp alternatives(t), do: [t]

  defp and_(ps) do
    case Enum.reject(ps, &(&1 == "true")) do
      [] -> "true"
      [p] -> p
      ps -> "(and #{Enum.join(ps, " ")})"
    end
  end

  defp or_(ps) do
    if "true" in ps, do: "true", else: "(or #{Enum.join(ps, " ")})"
  end
end
