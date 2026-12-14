defmodule Vex.Translator do
  @moduledoc false
  # Translates one function (its clauses and contract) into SMT-LIB terms and a
  # list of proof goals.
  #
  # Model:
  #   * Elixir integers -> SMT `Int` (unbounded, like the BEAM), booleans ->
  #     `Bool`, proper lists -> the datatype `(Lst T)`, ranges -> the record
  #     `(rng first last step)`, structs -> one datatype per struct module
  #     (see `Vex.Sort` and `Vex.Structs`).
  #   * Parameter types come from `@spec`, `is_integer/1` / `is_boolean/1` /
  #     `is_list/1` guards, and literal and list patterns. They are assumptions:
  #     the function is proved for inputs of those types.
  #   * `length/1`, `++` and `in` are recursive SMT functions per list sort.
  #     Z3 cannot prove facts like `length(l) >= 0` or
  #     `length(a ++ b) == length(a) + length(b)` or
  #     `x in a ++ b == (x in a or x in b)` for all lists (that needs
  #     induction), so they are asserted for each term the translation
  #     creates. Quantified axioms would do the same, but they make Z3 answer
  #     `unknown` instead of giving a counterexample.
  #   * Calls are modular: a callee's `requires` become goals at the call site,
  #     and its `ensures` become assumptions about a fresh result constant.
  #   * Self-calls also get a termination goal on the measure.
  #
  # Unsupported constructs `throw({:vex_unsupported, reason, line})`.

  defmodule State do
    @moduledoc false
    defstruct spec: nil,
              key: nil,
              sigs: %{},
              params: [],
              self_result: nil,
              decls: [],
              assumptions: [],
              goals: [],
              counter: 0,
              path: [],
              mode: :body,
              probe: false,
              calls: MapSet.new(),
              funs: MapSet.new(),
              preds: [],
              pred_names: %{},
              structs: MapSet.new(),
              apps: %{},
              facts: MapSet.new()
  end

  alias State, as: St

  @type_tests [
    :is_integer,
    :is_number,
    :is_boolean,
    :is_list,
    :is_atom,
    :is_tuple,
    :is_map,
    :is_struct
  ]
  alias Vex.{Inferred, Sort, Structs}

  @prelude """
  (declare-datatypes ((Rng 0)) (((rng (rfirst Int) (rlast Int) (rstep Int)))))
  (declare-datatypes ((Lst 1)) ((par (T) ((lnil) (lcons (lhd T) (ltl (Lst T)))))))
  (declare-datatypes ((Opt 1)) ((par (T) ((none) (some (val T))))))
  (define-fun ex_div ((a Int) (b Int)) Int
    (ite (= (>= a 0) (> b 0)) (div (abs a) (abs b)) (- (div (abs a) (abs b)))))
  (define-fun ex_rem ((a Int) (b Int)) Int (- a (* b (ex_div a b))))
  """

  @doc "SMT-LIB list datatype and Elixir's truncating `div/2` and `rem/2`."
  def prelude, do: @prelude

  # Struct sorts are themselves |quoted|, and quoted symbols cannot nest.
  def fun_name(kind, list_sort),
    do: "|#{kind} #{String.replace(Sort.smt(list_sort), "|", "")}|"

  @doc "Recursive definition of `length/1` (`:len`), `++` (`:app`) or `in` (`:mem`) on one list sort."
  def fun_def({kind, {:list, elem} = sort}) do
    {f, l, e} = {fun_name(kind, sort), Sort.smt(sort), Sort.smt(elem)}
    empty = "(= x (as lnil #{l}))"

    case kind do
      :len ->
        "(define-fun-rec #{f} ((x #{l})) Int (ite #{empty} 0 (+ 1 (#{f} (ltl x)))))\n"

      :app ->
        "(define-fun-rec #{f} ((x #{l}) (y #{l})) #{l} " <>
          "(ite #{empty} y (lcons (lhd x) (#{f} (ltl x) y))))\n"

      :mem ->
        "(define-fun-rec #{f} ((v #{e}) (x #{l})) Bool " <>
          "(ite #{empty} false (or (= (lhd x) v) (#{f} v (ltl x)))))\n"
    end
  end

  def param_const(name), do: "|p_#{name}|"

  @doc """
  Returns `{:ok, translation}` or `{:skip, reason, line}`.

  `sigs` maps `{module, name, arity}` of already-translated functions to
  `%{spec: spec, params: [{name, sort}], result: sort}`.
  """
  def function(spec, sigs) do
    {tr, notes} = Sort.recording(fn -> translate(spec, sigs) end)
    {:ok, Map.merge(tr, datatypes(tr, notes, spec.line))}
  catch
    {:vex_unsupported, reason, line} -> {:skip, reason, line || spec.line}
  end

  defp translate(spec, sigs) do
    params = param_sorts(spec)
    env = Map.new(params, fn {name, sort} -> {name, {param_const(name), sort}} end)

    st = %St{
      spec: spec,
      key: {spec.module, spec.name, spec.arity},
      sigs: sigs,
      params: params,
      decls: Enum.map(params, fn {n, s} -> {param_const(n), s} end)
    }

    st = Enum.reduce(params, st, fn {n, s}, st -> well_formed(st, param_const(n), s) end)

    # What the @spec says beyond the sort (which atoms, which union members)
    # is assumed of the parameters and checked of the result.
    {ptypes, rtype} = spec_types(spec)
    tpreds = type_preds(Enum.map(params, fn {n, s} -> {param_const(n), s} end), ptypes)

    {reqs, st} = contract_list(spec.requires, env, %{st | path: tpreds}, tpreds)
    reqs = tpreds ++ reqs

    sort =
      case spec_result(spec) do
        nil ->
          try do
            {{{_, sort}, _covered}, _} = clauses(spec, %{st | probe: true, path: reqs})
            Sort.ground(sort)
          catch
            :vex_sort_unknown ->
              case Inferred.result(spec.module, spec.name, spec.arity) |> inferred_sort() do
                nil ->
                  unsupported(
                    spec.line,
                    "cannot infer the result type of #{fa(spec)}; add a @spec"
                  )

                sort ->
                  Sort.ground(sort)
              end
          end

        sort ->
          sort
      end

    st = %{st | self_result: sort, path: reqs}
    {{{result, body_sort}, covered}, st} = clauses(spec, st)
    result = cast!(result, body_sort, sort, spec.line, "the result of #{fa(spec)}")

    ens_path = reqs ++ [covered]
    env_r = Map.put(env, :result, {result, sort})
    {ens, st} = contract_list(spec.ensures, env_r, %{st | path: ens_path}, ens_path)

    st =
      case rtype && Sort.type_pred(result, sort, rtype) do
        {p, _} when p != "true" ->
          goal(
            %{st | path: ens_path},
            p,
            "the result matches @spec `#{src(unname(rtype))}`",
            spec.line
          )

        _ ->
          st
      end

    st =
      spec.ensures
      |> Enum.zip(ens)
      |> Enum.reduce(st, fn {ast, t}, st -> goal(st, t, "ensures #{src(ast)}", line(ast)) end)

    goals = Enum.reverse(st.goals)

    goals =
      if spec.requires == [],
        do: goals,
        else: [
          %{
            kind: :satisfiable,
            path: [],
            assumptions: [],
            cond: and_(reqs),
            desc: "requires is satisfiable",
            line: spec.line
          }
          | goals
        ]

    %{
      params: params,
      result_sort: sort,
      decls: Enum.reverse(st.decls),
      funs: st.funs,
      preds: Enum.reverse(st.preds),
      struct_mods: st.structs,
      facts: st.facts,
      goals: goals,
      calls: MapSet.delete(st.calls, st.key)
    }
  end

  # -- clauses -----------------------------------------------------------------

  defp clauses(spec, st) do
    terms = Enum.map(st.params, fn {n, s} -> {param_const(n), s} end)

    {arms, st} =
      Enum.flat_map_reduce(spec.clauses, st, fn cl, st ->
        {alts, st} = match_clause(cl.args, terms, cl.guards, %{}, st, cl.line)
        {for({conds, cenv, why} <- alts, do: {and_(conds), cenv, cl.body, why}), st}
      end)

    covered = or_(Enum.map(arms, &elem(&1, 0)))
    st = goal(st, covered, "a clause of #{fa(spec)} matches (no FunctionClauseError)", spec.line)

    {res, st} =
      arms(
        st,
        Enum.map(arms, fn {c, cenv, body, why} -> {c, &expr(body, cenv, &1), why} end),
        spec.line
      )

    {{res, covered}, st}
  end

  # Builds an if-then-else chain. Each arm runs with its condition (and the
  # negation of the earlier ones) added to the path. In probe mode, arms whose
  # type depends on the unknown result type of the function are skipped.
  defp arms(st, arms, line) do
    base = st.path

    {results, st, _} =
      Enum.reduce(arms, {[], st, []}, fn arm, {acc, st, negs} ->
        {c, fun, why} =
          case arm do
            {c, fun} -> {c, fun, nil}
            arm -> arm
          end

        st1 = %{st | path: base ++ negs ++ [c]}

        {res, st1} =
          try do
            fun.(st1)
          catch
            :vex_sort_unknown when st.probe ->
              {:unknown, st1}

            {:vex_unsupported, reason, l} when why != nil ->
              {:unknown, unreachable(st1, why, reason, l || line)}
          end

        {[{c, res} | acc], %{st1 | path: base}, negs ++ [neg(c)]}
      end)

    case Enum.reject(results, &match?({_, :unknown}, &1)) do
      [] ->
        if st.probe,
          do: throw(:vex_sort_unknown),
          else: unsupported(line, "no branch has code that fits its types")

      known ->
        sort = Enum.reduce(known, :any, fn {_, {_, s}}, acc -> Sort.join(acc, s) end)
        sort = if match?({:union, _}, sort), do: Sort.ground(sort), else: sort

        if match?({:union, _}, sort) and Sort.contains_range?(sort),
          do: unsupported(line, "branches return a range or a value of another type")

        # `results` is in reverse order: the last arm (the final else) comes first.
        [{_, {last, last_sort}} | rest] = known
        to = fn t, s -> cast!(t, s, sort, line, "a branch") end

        term =
          Enum.reduce(rest, to.(last, last_sort), fn {c, {t, s}}, acc ->
            "(ite #{c} #{to.(t, s)} #{acc})"
          end)

        {{term, sort}, st}
    end
  end

  # Returns `{[{conds, env}], st}`: one alternative per way the patterns can
  # match (see `pattern/5`), each with the guard.
  defp match_clause(patterns, terms, guards, env, st, line) do
    alts =
      patterns
      |> Enum.zip(terms)
      |> Enum.reduce([{[], env, []}], fn {p, t}, alts ->
        then_match(alts, &pattern(p, t, &1, &2, line))
      end)

    # When a pattern matches several union members, an alternative whose
    # guard or body does not fit its types may be dropped, provided it can be
    # proved unreachable. `why` says which pattern it came from.
    why = if match?([_, _ | _], alts), do: "`#{Enum.map_join(patterns, ", ", &src/1)}`"

    {alts, st} =
      Enum.flat_map_reduce(alts, st, fn {conds, env, _bound}, st ->
        try do
          {gterms, st} = Enum.map_reduce(guards, st, &guard(&1, env, &2))
          gconds = if guards == [], do: [], else: [or_(gterms)]
          env = if match?([_], guards), do: narrow(env, hd(guards)), else: env
          {[{conds ++ gconds, env, why}], st}
        catch
          {:vex_unsupported, reason, _} when why != nil ->
            {[], unreachable(%{st | path: st.path ++ conds}, why, reason, line)}
        end
      end)

    {alts, st}
  end

  defp unreachable(st, why, reason, line) do
    path = st.path
    st = goal(st, "false", "#{why} only matches values its code can handle (#{reason})", line)
    %{st | path: path}
  end

  defp guard(g, env, st) do
    mode = st.mode
    {{t, _}, st} = bool!(g, env, %{st | mode: :guard})
    {t, %{st | mode: mode}}
  end

  # -- patterns ----------------------------------------------------------------

  # Matches pattern `p` against the value `{term, sort}`. Returns a list of
  # alternatives `{conds, env, bound}`. There is more than one only when `p`
  # can match several members of a union and binds variables in them (say
  # `{:ok, v}` against `{:ok, integer()} | {:error, atom()}`, where `v` has a
  # different type in each); the alternatives exclude each other.
  defp pattern(n, val, env, bound, _line) when is_integer(n),
    do: [{[eq(val, {int_lit(n), :int})], env, bound}]

  defp pattern({:-, _, [n]}, val, env, bound, _line) when is_integer(n),
    do: [{[eq(val, {int_lit(-n), :int})], env, bound}]

  defp pattern(b, val, env, bound, _line) when is_boolean(b),
    do: [{[eq(val, {Atom.to_string(b), :bool})], env, bound}]

  defp pattern({:^, meta, [{v, _, ctx}]}, val, env, bound, _line)
       when is_atom(v) and is_atom(ctx) do
    case Map.fetch(env, v) do
      {:ok, pinned} -> [{[eq(val, pinned)], env, bound}]
      :error -> unsupported(meta[:line], "unbound pinned variable `^#{v}`")
    end
  end

  defp pattern({v, _, ctx}, val, env, bound, _line) when is_atom(v) and is_atom(ctx) do
    cond do
      String.starts_with?(Atom.to_string(v), "_") -> [{[], env, bound}]
      v in bound -> [{[eq(val, Map.fetch!(env, v))], env, bound}]
      true -> [{[], Map.put(env, v, val), [v | bound]}]
    end
  end

  defp pattern(a, val, env, bound, _line) when is_atom(a),
    do: [{[eq(val, {Sort.atom_const(a), :atom})], env, bound}]

  # A structural pattern on a union applies to the members it can match.
  defp pattern(p, {t, {:union, ms} = u}, env, bound, line)
       when is_list(p) or
              (is_tuple(p) and
                 (tuple_size(p) == 2 or elem(p, 0) in [:{}, :%, :%{}, :.., :..//])) do
    alts =
      for m <- ms,
          {cs, env2, bound2} <-
            pattern(p, {"(#{Sort.union_sel(u, m)} #{t})", m}, env, bound, line),
          "false" not in cs,
          do: {[Sort.is(Sort.union_ctor(u, m), t) | cs], env2, bound2}

    cond do
      alts == [] ->
        [{["false"], env, bound}]

      # Nothing bound: one alternative is enough.
      Enum.all?(alts, fn {_, _, b} -> b == bound end) ->
        [{[or_(for {cs, _, _} <- alts, do: and_(cs))], env, bound}]

      true ->
        alts
    end
  end

  defp pattern({a, b}, val, env, bound, line), do: tuple_pattern([a, b], val, env, bound, line)

  defp pattern({:{}, _, elems}, val, env, bound, line) when is_list(elems),
    do: tuple_pattern(elems, val, env, bound, line)

  defp pattern(list, {t, s}, env, bound, line) when is_list(list) do
    case Sort.unify(s, {:list, :any}) do
      :error ->
        [{["false"], env, bound}]

      {:ok, {:list, e} = ls} ->
        case list do
          [] ->
            [{[is_nil(t, ls)], env, bound}]

          _ ->
            {h, rest} = uncons(list)

            [{[neg(is_nil(t, ls))], env, bound}]
            |> then_match(&pattern(h, {"(lhd #{t})", e}, &1, &2, line))
            |> then_match(&pattern(rest, {"(ltl #{t})", ls}, &1, &2, line))
        end
    end
  end

  defp pattern({op, _, args}, {t, s}, env, bound, line)
       when op in [:.., :..//] and length(args) in [2, 3] do
    if s == :range do
      args
      |> Enum.zip(["rfirst", "rlast", "rstep"])
      |> Enum.reduce([{[], env, bound}], fn {p, f}, alts ->
        then_match(alts, &pattern(p, {"(#{f} #{t})", :int}, &1, &2, line))
      end)
    else
      [{["false"], env, bound}]
    end
  end

  defp pattern({:%, _, [mod, {:%{}, _, kv}]}, {t, s}, env, bound, line) when is_atom(mod) do
    if s == struct_sort(mod) and mod != Range,
      do: field_patterns(mod, kv, t, env, bound, line),
      else: [{["false"], env, bound}]
  end

  # A map pattern `%{k: p}` on a struct.
  defp pattern({:%{}, _, kv}, {t, {:struct, mod}}, env, bound, line) when is_list(kv),
    do: field_patterns(mod, kv, t, env, bound, line)

  defp pattern({:%{}, _, kv}, {t, {:rec, fs} = r}, env, bound, line) when is_list(kv) do
    Enum.reduce(kv, [{[], env, bound}], fn {k, p}, alts ->
      case is_atom(k) && Keyword.fetch(fs, k) do
        {:ok, fsort} ->
          then_match(alts, &pattern(p, {"(#{Sort.rec_sel(r, k)} #{t})", fsort}, &1, &2, line))

        _ ->
          [{["false"], env, bound}]
      end
    end)
  end

  defp pattern({:%{}, _, kv}, {t, {:dmap, ks, vs}}, env, bound, line) when is_list(kv) do
    Enum.reduce(kv, [{[], env, bound}], fn {k, p}, alts ->
      key =
        case k do
          {:^, _, [{v, _, ctx}]} when is_atom(v) and is_atom(ctx) -> Map.get(env, v)
          k when is_integer(k) or is_atom(k) -> elem(expr(k, %{}, %St{}), 0)
          _ -> nil
        end

      case key && coerce(elem(key, 0), elem(key, 1), ks) do
        nil ->
          unsupported(
            line,
            "map pattern key `#{src(k)}` must be a literal or pinned #{Sort.show(ks)}"
          )

        kt ->
          got = "(select #{t} #{kt})"

          then_match(alts, fn env, bound ->
            for {cs, env, bound} <- pattern(p, {"(val #{got})", vs}, env, bound, line),
                do: {["(not (= #{got} #{Sort.none(vs)}))" | cs], env, bound}
          end)
      end
    end)
  end

  # A range is a map too (a struct); its fields are not modelled as one.
  defp pattern({:%{}, _, _} = p, {_, :range}, _env, _bound, line),
    do: unsupported(line, "map pattern `#{src(p)}` on a range")

  defp pattern({:%{}, _, kv}, _val, env, bound, _line) when is_list(kv),
    do: [{["false"], env, bound}]

  defp pattern({:=, _, [a, b]}, val, env, bound, line) do
    [{[], env, bound}]
    |> then_match(&pattern(a, val, &1, &2, line))
    |> then_match(&pattern(b, val, &1, &2, line))
  end

  defp pattern(other, _val, _env, _bound, line),
    do: unsupported(line_of(other) || line, "unsupported pattern `#{src(other)}`")

  defp tuple_pattern(elems, {t, s}, env, bound, line) do
    case s do
      {:tuple, ss} when length(ss) == length(elems) ->
        [elems, ss, 0..(length(ss) - 1)//1]
        |> Enum.zip()
        |> Enum.reduce([{[], env, bound}], fn {p, es, i}, alts ->
          then_match(alts, &pattern(p, {"(#{Sort.tuple_sel(s, i)} #{t})", es}, &1, &2, line))
        end)

      _ ->
        [{["false"], env, bound}]
    end
  end

  # Continues each alternative with `fun.(env, bound)`, joining conditions.
  defp then_match(alts, fun) do
    Enum.flat_map(alts, fn {cs, env, bound} ->
      for {cs2, env2, bound2} <- fun.(env, bound), do: {cs ++ cs2, env2, bound2}
    end)
  end

  # -- expressions -------------------------------------------------------------

  defp expr(n, _env, st) when is_integer(n), do: {{int_lit(n), :int}, st}
  defp expr(b, _env, st) when is_boolean(b), do: {{Atom.to_string(b), :bool}, st}
  defp expr(a, _env, st) when is_atom(a), do: {{Sort.atom_const(a), :atom}, st}

  defp expr([], _env, st), do: {{"(as lnil #{Sort.smt({:list, :any})})", {:list, :any}}, st}

  defp expr(list, env, st) when is_list(list) do
    {h, rest} = uncons(list)
    {{th, sh}, st} = expr(h, env, st)
    {{tt, stl}, st} = expr(rest, env, st)

    case Sort.unify(stl, {:list, sh}) do
      {:ok, {:list, :range}} ->
        unsupported(line_of(h) || st.spec.line, "lists of ranges are not supported")

      {:ok, {:list, e} = ls} ->
        {{"(lcons #{Sort.cast(th, sh, e)} #{Sort.cast(tt, stl, ls)})", ls}, st}

      :error ->
        unsupported(line_of(h) || st.spec.line, "improper or mixed-type list `#{src(list)}`")
    end
  end

  defp expr({op, meta, [l]} = ast, env, st) when op in [:hd, :tl] do
    {{t, {:list, e} = s}, st} = list!(l, env, st)

    st =
      goal(
        st,
        neg(is_nil(t, s)),
        "#{op}/1 gets a non-empty list in `#{src(ast)}`",
        meta[:line]
      )

    if op == :hd, do: {{"(lhd #{t})", e}, st}, else: {{"(ltl #{t})", s}, st}
  end

  defp expr({:length, _, [l]}, env, st) do
    {{t, s}, st} = list!(l, env, st)
    g = Sort.ground(s)
    {term, st} = len_term(st, Sort.cast(t, s, g), g)
    {{term, :int}, st}
  end

  defp expr({:++, meta, [a, b]} = ast, env, st) do
    {{ta, sa}, st} = list!(a, env, st)
    {{tb, sb}, st} = list!(b, env, st)

    s =
      case Sort.unify(sa, sb) do
        {:ok, s} -> Sort.ground(s)
        :error -> unsupported(meta[:line], "`#{src(ast)}` joins lists of different types")
      end

    {ta, tb} = {Sort.cast(ta, sa, s), Sort.cast(tb, sb, s)}
    term = "(#{fun_name(:app, s)} #{ta} #{tb})"
    st = use_fun(st, :app, s)
    {la, st} = len_term(st, ta, s)
    {lb, st} = len_term(st, tb, s)
    {lr, st} = len_term(st, term, s)
    st = %{st | apps: Map.put(st.apps, term, {ta, tb})}
    {{term, s}, fact(st, "(= #{lr} (+ #{la} #{lb}))")}
  end

  # `first..last` counts down when first > last.
  defp expr({:.., _, [a, b]}, env, st) do
    {{ta, _}, st} = int!(a, env, st)
    {{tb, _}, st} = int!(b, env, st)
    {{"(rng #{ta} #{tb} (ite (<= #{ta} #{tb}) 1 (- 1)))", :range}, st}
  end

  defp expr({:..//, meta, [a, b, step]} = ast, env, st) do
    {{ta, _}, st} = int!(a, env, st)
    {{tb, _}, st} = int!(b, env, st)
    {{ts, _}, st} = int!(step, env, st)
    # A literal non-zero step needs no goal, which also lets `x in a..b//2`
    # appear in guards.
    st =
      if is_integer(step) and step != 0,
        do: st,
        else:
          goal(st, "(not (= #{ts} 0))", "range step is non-zero in `#{src(ast)}`", meta[:line])

    {{"(rng #{ta} #{tb} #{ts})", :range}, st}
  end

  # `r.first` on a range, `s.field` on a struct.
  defp expr({{:., _, [r, field]}, meta, []} = ast, env, st)
       when is_atom(field) and not is_atom(r) do
    {{t, s}, st} = expr(r, env, st)

    case s do
      :range when field in [:first, :last, :step] ->
        {{"(r#{field} #{t})", :int}, st}

      {:struct, mod} ->
        {info, st} = struct_info!(st, mod, meta[:line])

        case List.keyfind(info.fields, field, 0) do
          {^field, fs} -> {{"(#{Structs.selector(mod, field)} #{t})", fs}, st}
          nil -> unsupported(meta[:line], "%#{inspect(mod)}{} has no field `#{field}`")
        end

      {:rec, _} ->
        {rec_field!({t, s}, field, meta[:line]), st}

      {:dmap, _, _} ->
        map_fetch!({t, s}, {Sort.atom_const(field), :atom}, ast, st, meta[:line])

      _ ->
        unsupported(
          meta[:line],
          "`#{src(ast)}` needs a range, a struct or a map, got #{Sort.show(s)}"
        )
    end
  end

  # `%Mod{k: v}` and `%Mod{base | k: v}`.
  defp expr({:%, meta, [mod, {:%{}, _, kv}]}, env, st) when is_atom(mod) do
    case kv do
      [{:|, _, [base, updates]}] -> build_struct(mod, base, updates, env, st, meta[:line])
      _ -> build_struct(mod, nil, kv, env, st, meta[:line])
    end
  end

  # `%{base | k: v}` on a struct or a map: every key must already exist.
  defp expr({:%{}, meta, [{:|, _, [base, updates]}]} = ast, env, st) do
    line = meta[:line]
    {{_, s}, _} = expr(base, env, st)

    case s do
      {:struct, mod} ->
        build_struct(mod, base, updates, env, st, line)

      {:rec, fs} ->
        {{t, _}, st} = expr(base, env, st)

        Enum.reduce(updates, {{t, s}, st}, fn {k, v}, {m, st} ->
          unless is_atom(k) and Keyword.has_key?(fs, k),
            do:
              unsupported(
                line,
                "`#{src(ast)}` updates key #{inspect(k)}, which #{Sort.show(s)} lacks"
              )

          {val, st} = expr(v, env, st)
          {rec_put(m, k, val), st}
        end)

      {:dmap, _, _} ->
        {m, st} = expr(base, env, st)

        Enum.reduce(updates, {m, st}, fn {k, v}, {m, st} ->
          {key, st} = expr(k, env, st)
          {_, st} = map_fetch!(m, key, ast, st, line)
          {val, st} = expr(v, env, st)
          {{map_store(m, key, val, line), s}, st}
        end)

      _ ->
        unsupported(line, "`#{src(ast)}` needs a struct or a map, got #{Sort.show(s)}")
    end
  end

  # A map literal: fixed atom keys, or a dynamic map.
  defp expr({:%{}, meta, kv} = ast, env, st) when is_list(kv) do
    line = meta[:line]
    {keys, vals} = Enum.unzip(kv)

    if :__struct__ in keys,
      do: unsupported(line, "`#{src(ast)}` builds a struct by hand; use `%Mod{}`")

    if Enum.all?(keys, &is_atom/1) do
      if length(Enum.uniq(keys)) != length(keys),
        do: unsupported(line, "duplicate keys in `#{src(ast)}`")

      {vals, st} = Enum.map_reduce(vals, st, &expr(&1, env, &2))
      fields = keys |> Enum.zip(vals) |> Enum.sort()
      {rec_term(fields), st}
    else
      {ks, st} = Enum.map_reduce(keys, st, &expr(&1, env, &2))
      {vs, st} = Enum.map_reduce(vals, st, &expr(&1, env, &2))

      join = fn vals ->
        vals |> Enum.map(&Sort.ground(elem(&1, 1))) |> Enum.reduce(&Sort.join(&2, &1))
      end

      d = Sort.ground({:dmap, join.(ks), join.(vs)})

      if Sort.contains_range?(d), do: unsupported(line, "maps of ranges are not supported")

      term =
        Enum.zip(ks, vs)
        |> Enum.reduce({Sort.empty_dmap(d), d}, fn {k, v}, m -> {map_store(m, k, v, line), d} end)

      {term, st}
    end
  end

  defp expr({{:., _, [Access, :get]}, meta, [m, k]} = ast, env, st),
    do: map_call(:get, [m, k], ast, env, st, meta[:line])

  defp expr({{:., _, [Map, f]}, meta, args} = ast, env, st)
       when {f, length(args)} in [get: 2, get: 3, fetch!: 2, has_key?: 2, put: 3, delete: 2],
       do: map_call(f, args, ast, env, st, meta[:line])

  defp expr({:map_size, meta, [m]} = ast, env, st) do
    case expr(m, env, st) do
      {{_, {:rec, fs}}, st} ->
        {{int_lit(length(fs)), :int}, st}

      {{_, s}, _} ->
        unsupported(meta[:line], "`#{src(ast)}` needs a map with fixed keys, got #{Sort.show(s)}")
    end
  end

  defp expr({{:., _, [Range, :size]}, _, [r]}, env, st) do
    {{t, _}, st} = typed!(r, env, st, :range)
    {{range_size(t), :int}, st}
  end

  defp expr({:in, meta, [x, r]} = ast, env, st) do
    {{tx, sx}, st} = expr(x, env, st)
    {{tr, sr}, st} = expr(r, env, st)

    case sr do
      :range ->
        tx = cast!(tx, sx, :int, meta[:line], "the left side of `#{src(ast)}`")
        {{range_mem(tx, tr), :bool}, st}

      _ ->
        list_in(ast, {tx, sx}, {tr, sr}, st)
    end
  end

  defp expr({:__vex_unsupported_body__, keys}, _env, st),
    do:
      unsupported(
        st.spec.line,
        "function bodies with #{inspect(keys -- [:do])} are not supported"
      )

  defp expr({a, b}, env, st), do: tuple([a, b], env, st)
  defp expr({:{}, _, elems}, env, st) when is_list(elems), do: tuple(elems, env, st)

  defp expr({:elem, meta, [tup, i]} = ast, env, st) do
    {{t, s}, st} = expr(tup, env, st)

    case s do
      {:tuple, ss} when is_integer(i) and i >= 0 and i < length(ss) ->
        {{"(#{Sort.tuple_sel(s, i)} #{t})", Enum.at(ss, i)}, st}

      _ ->
        unsupported(
          meta[:line],
          "`#{src(ast)}` needs a tuple and a literal index within it, got #{Sort.show(s)}"
        )
    end
  end

  defp expr({:tuple_size, meta, [tup]} = ast, env, st) do
    case expr(tup, env, st) do
      {{_, {:tuple, ss}}, st} ->
        {{int_lit(length(ss)), :int}, st}

      {{_, s}, _} ->
        unsupported(meta[:line], "`#{src(ast)}` needs a tuple, got #{Sort.show(s)}")
    end
  end

  defp expr({:is_nil, meta, [a]}, env, st), do: expr({:==, meta, [a, nil]}, env, st)

  defp expr({:__block__, _, [e]}, env, st), do: expr(e, env, st)
  defp expr({:__block__, _, exprs}, env, st) when exprs != [], do: block(exprs, env, st)
  defp expr({:=, _, [_, _]} = ast, env, st), do: block([ast], env, st)

  defp expr({:|>, _, [l, {f, m, args}]}, env, st) when is_list(args),
    do: expr({f, m, [l | args]}, env, st)

  defp expr({op, _, [a, b]}, env, st) when op in [:+, :-, :*] do
    {{ta, _}, st} = int!(a, env, st)
    {{tb, _}, st} = int!(b, env, st)
    {{"(#{op} #{ta} #{tb})", :int}, st}
  end

  defp expr({:-, _, [a]}, env, st) do
    {{ta, _}, st} = int!(a, env, st)
    {{"(- #{ta})", :int}, st}
  end

  defp expr({:+, _, [a]}, env, st), do: int!(a, env, st)

  defp expr({:/, meta, [_, _]}, _env, _st),
    do: unsupported(meta[:line], "`/` returns a float; floats are not supported (use div/2)")

  defp expr({op, meta, [a, b]} = ast, env, st) when op in [:==, :===, :!=, :!==] do
    {va, st} = expr(a, env, st)
    {vb, st} = expr(b, env, st)

    t =
      try do
        eq(va, vb)
      catch
        {:vex_unsupported, reason, nil} -> unsupported(meta[:line], "#{reason} in `#{src(ast)}`")
      end

    {{if(op in [:!=, :!==], do: neg(t), else: t), :bool}, st}
  end

  defp expr({op, _, [a, b]}, env, st) when op in [:<, :>, :<=, :>=] do
    {{ta, _}, st} = int!(a, env, st)
    {{tb, _}, st} = int!(b, env, st)
    {{"(#{op} #{ta} #{tb})", :bool}, st}
  end

  defp expr({op, _, [a, b]}, env, st) when op in [:and, :&&] do
    {{ta, _}, st} = bool!(a, env, st)
    {{tb, _}, st} = in_path(st, [ta], &bool!(b, narrow(env, a), &1))
    {{"(and #{ta} #{tb})", :bool}, st}
  end

  defp expr({op, _, [a, b]}, env, st) when op in [:or, :||] do
    {{ta, _}, st} = bool!(a, env, st)
    {{tb, _}, st} = in_path(st, [neg(ta)], &bool!(b, env, &1))
    {{"(or #{ta} #{tb})", :bool}, st}
  end

  defp expr({op, _, [a]}, env, st) when op in [:not, :!] do
    {{ta, _}, st} = bool!(a, env, st)
    {{neg(ta), :bool}, st}
  end

  defp expr({op, meta, [a, b]} = ast, env, st) when op in [:div, :rem] do
    {{ta, _}, st} = int!(a, env, st)
    {{tb, _}, st} = int!(b, env, st)
    st = goal(st, "(not (= #{tb} 0))", "no division by zero in `#{src(ast)}`", meta[:line])
    {{"(ex_#{op} #{ta} #{tb})", :int}, st}
  end

  defp expr({:abs, _, [a]}, env, st) do
    {{ta, _}, st} = int!(a, env, st)
    {{"(abs #{ta})", :int}, st}
  end

  defp expr({op, _, [a, b]}, env, st) when op in [:max, :min] do
    {{ta, _}, st} = int!(a, env, st)
    {{tb, _}, st} = int!(b, env, st)
    cmp = if op == :max, do: ">=", else: "<="
    {{"(ite (#{cmp} #{ta} #{tb}) #{ta} #{tb})", :int}, st}
  end

  defp expr({op, _, [a | extra]}, env, st)
       when op in @type_tests and
              (extra == [] or (op == :is_struct and length(extra) == 1 and is_atom(hd(extra)))) do
    {{t, sort}, st} = expr(a, env, st)

    test =
      case sort do
        {:union, ms} = u ->
          or_(for m <- ms, test_matches?(op, extra, m), do: Sort.is(Sort.union_ctor(u, m), t))

        s ->
          to_string(test_matches?(op, extra, s))
      end

    {{test, :bool}, st}
  end

  defp expr({:if, meta, [c, opts]}, env, st) when is_list(opts) do
    {d, e} = if_branches(opts, meta, "if")
    {{tc, _}, st} = bool!(c, env, st)
    arms(st, [{tc, &expr(d, narrow(env, c), &1)}, {"true", &expr(e, env, &1)}], meta[:line])
  end

  defp expr({:unless, meta, [c, opts]}, env, st) when is_list(opts) do
    {d, e} = if_branches(opts, meta, "unless")
    {{tc, _}, st} = bool!(c, env, st)
    arms(st, [{neg(tc), &expr(d, env, &1)}, {"true", &expr(e, env, &1)}], meta[:line])
  end

  defp expr({:cond, meta, [[do: clauses]]}, env, st) do
    {conds, st, _} =
      Enum.reduce(clauses, {[], st, []}, fn {:->, _, [[c], _body]}, {acc, st, negs} ->
        {{tc, _}, st} = in_path(st, negs, &bool!(c, env, &1))
        {acc ++ [tc], st, negs ++ [neg(tc)]}
      end)

    st =
      if "true" in conds,
        do: st,
        else: goal(st, or_(conds), "a cond clause matches (no CondClauseError)", meta[:line])

    arms(
      st,
      Enum.zip_with(conds, clauses, fn c, {:->, _, [[ca], b]} ->
        {c, &expr(b, narrow(env, ca), &1)}
      end),
      meta[:line]
    )
  end

  defp expr({:case, meta, [subject, [do: clauses]]}, env, st) do
    {val, st} = expr(subject, env, st)

    {arms_, st} =
      Enum.flat_map_reduce(clauses, st, fn {:->, m, [[p], body]}, st ->
        {pat, guards} =
          case p do
            {:when, _, [pat, g]} -> {pat, [g]}
            pat -> {pat, []}
          end

        {alts, st} = match_clause([pat], [val], guards, env, st, m[:line])
        {for({conds, cenv, why} <- alts, do: {and_(conds), cenv, body, why}), st}
      end)

    covered = or_(Enum.map(arms_, &elem(&1, 0)))
    st = goal(st, covered, "a case clause matches (no CaseClauseError)", meta[:line])

    arms(
      st,
      Enum.map(arms_, fn {c, cenv, b, why} -> {c, &expr(b, cenv, &1), why} end),
      meta[:line]
    )
  end

  defp expr({name, meta, ctx}, env, st) when is_atom(name) and is_atom(ctx) do
    case Map.fetch(env, name) do
      {:ok, val} -> {val, st}
      :error -> unsupported(meta[:line], "unbound variable `#{name}`")
    end
  end

  defp expr({f, meta, args}, env, st) when is_atom(f) and is_list(args),
    do: call({st.spec.module, f, length(args)}, "#{f}/#{length(args)}", meta, args, env, st)

  # Enum.all?/2 and Enum.any?/2 on a list with an anonymous function.
  defp expr({{:., _, [Enum, op]}, meta, [list, fun]} = ast, env, st) when op in [:all?, :any?] do
    {{tl, sl}, st} = list!(list, env, st)
    s = Sort.ground(sl)
    {pred, st} = predicate(op, fun, s, env, st, meta[:line], ast)
    pred_term(st, pred, Sort.cast(tl, sl, s))
  end

  defp expr({{:., _, [Enum, :member?]}, meta, [list, x]}, env, st),
    do: expr({:in, meta, [x, list]}, env, st)

  defp expr({{:., _, [Enum, :count]}, meta, [list]}, env, st),
    do: expr({:length, meta, [list]}, env, st)

  # A call to a function of another module that uses Vex.
  defp expr({{:., _, [mod, f]}, meta, args} = ast, env, st)
       when is_atom(mod) and is_atom(f) and is_list(args) do
    key = {mod, f, length(args)}

    case st.sigs[key] do
      %{spec: %{kind: :defp}} ->
        unsupported(meta[:line], "#{inspect(mod)}.#{f}/#{length(args)} is private")

      nil when key != st.key ->
        unsupported(
          meta[:line],
          "remote call to #{inspect(mod)}.#{f}/#{length(args)}, which is not a verifiable " <>
            "function of a module that uses Vex (`#{src(ast)}`)"
        )

      _ ->
        call(key, "#{inspect(mod)}.#{f}/#{length(args)}", meta, args, env, st)
    end
  end

  defp expr({{:., _, _}, meta, _} = ast, _env, _st),
    do: unsupported(meta[:line], "remote calls are not supported (`#{src(ast)}`)")

  defp expr(ast, _env, st),
    do: unsupported(line_of(ast) || st.spec.line, "unsupported expression `#{src(ast)}`")

  defp block(exprs, env, st) do
    {last, init} = List.pop_at(exprs, -1)

    {env, st} =
      Enum.reduce(init, {env, st}, fn
        {:=, m, [pat, rhs]}, {env, st} ->
          {val, st} = expr(rhs, env, st)
          bind(pat, val, env, st, m[:line])

        e, {env, st} ->
          {_, st} = expr(e, env, st)
          {env, st}
      end)

    case last do
      {:=, m, [pat, rhs]} ->
        {val, st} = expr(rhs, env, st)
        {_env, st} = bind(pat, val, env, st, m[:line])
        {val, st}

      e ->
        expr(e, env, st)
    end
  end

  defp bind(pat, val, env, st, line) do
    {conds, env, _} =
      case pattern(pat, val, env, [], line) do
        [alt] ->
          alt

        _ ->
          unsupported(line, "`#{src(pat)} = ...` can match values of several types; use `case`")
      end

    st =
      if conds == [],
        do: st,
        else: goal(st, and_(conds), "match succeeds in `#{src(pat)} = ...` (no MatchError)", line)

    {env, st}
  end

  # A missing `else` returns nil.
  defp if_branches(opts, meta, kw) do
    case Keyword.fetch(opts, :do) do
      {:ok, d} -> {d, Keyword.get(opts, :else)}
      :error -> unsupported(meta[:line], "`#{kw}` needs a `do` block")
    end
  end

  # -- calls -------------------------------------------------------------------

  defp call(key, name, meta, args, env, st) do
    line = meta[:line]

    if st.mode in [:contract, :callsite, :guard, :lambda] do
      unsupported(line, "calls to #{name} are not allowed in contracts or guards")
    end

    {callee, param_sorts, rsort} =
      cond do
        key == st.key ->
          {st.spec, st.params, st.self_result || throw(:vex_sort_unknown)}

        sig = Map.get(st.sigs, key) ->
          {sig.spec, sig.params, sig.result}

        true ->
          unsupported(line, "call to #{name}, which is not a verifiable function")
      end

    {vals, st} = Enum.map_reduce(args, st, &expr(&1, env, &2))

    vals =
      Enum.zip_with(vals, param_sorts, fn {t, s}, {p, ps} ->
        {cast!(t, s, ps, line, "argument `#{p}` of #{name}"), ps}
      end)

    cenv = Map.new(Enum.zip(param_sorts, vals), fn {{n, _}, v} -> {n, v} end)
    st = if key == st.key, do: termination(st, cenv, line), else: st

    {ptypes, rtype} = spec_types(callee)

    st =
      param_sorts
      |> Enum.zip(vals)
      |> Enum.with_index()
      |> Enum.reduce(st, fn {{{p, ps}, {t, _}}, i}, st ->
        case if(i < length(ptypes), do: {:ok, Enum.at(ptypes, i)}) do
          nil ->
            st

          {:ok, type} ->
            case Sort.type_pred(t, ps, type) do
              {"true", _} ->
                st

              {c, _} ->
                goal(
                  st,
                  c,
                  "argument `#{p}` of #{name} matches @spec `#{src(unname(type))}`",
                  line
                )
            end
        end
      end)

    argpreds = type_preds(vals, ptypes)
    {reqs, st} = callsite(callee.requires, cenv, st)

    st =
      Enum.zip(callee.requires, reqs)
      |> Enum.reduce(st, fn {ast, t}, st ->
        goal(st, t, "precondition of #{name}: #{src(ast)}", line)
      end)

    {r, st} = fresh(st, rsort)

    {ens, st} =
      if callee.ensures == [],
        do: {[], st},
        else: callsite(callee.ensures, Map.put(cenv, :result, {r, rsort}), st)

    rpred = if rtype, do: elem(Sort.type_pred(r, rsort, rtype), 0), else: "true"

    st =
      case Enum.reject(ens ++ [rpred], &(&1 == "true")) do
        [] ->
          st

        post ->
          fact = "(=> #{and_(st.path ++ argpreds ++ reqs)} #{and_(post)})"
          %{st | assumptions: [fact | st.assumptions]}
      end

    {{r, rsort}, %{st | calls: MapSet.put(st.calls, key)}}
  end

  defp termination(st, cenv, line) do
    measure =
      st.spec.decreases ||
        case Enum.find(st.params, fn {_, s} -> s in [:int, :range] or match?({:list, _}, s) end) do
          {n, :int} ->
            {n, [], nil}

          {n, :range} ->
            {{:., [], [Range, :size]}, [], [{n, [], nil}]}

          {n, _list} ->
            {:length, [], [{n, [], nil}]}

          nil ->
            unsupported(
              line,
              "recursive call needs an integer, list or range parameter, or a `decreases` clause"
            )
        end

    penv = Map.new(st.params, fn {n, s} -> {n, {param_const(n), s}} end)
    {[m0], st} = callsite([measure], penv, st, &int!/3)
    {[m1], st} = callsite([measure], cenv, st, &int!/3)

    goal(
      st,
      "(and (>= #{m1} 0) (< #{m1} #{m0}))",
      "termination: `#{src(measure)}` decreases and stays non-negative",
      line
    )
  end

  defp struct_sort(Range), do: :range
  defp struct_sort(mod), do: {:struct, mod}

  defp struct_info!(st, mod, line) do
    case Structs.info(mod) do
      {:ok, info} -> {info, %{st | structs: MapSet.put(st.structs, mod)}}
      {:error, reason} -> unsupported(line, reason)
    end
  end

  defp build_struct(mod, base, kv, env, st, line) do
    {info, st} = struct_info!(st, mod, line)

    unless Keyword.keyword?(kv),
      do: unsupported(line, "struct fields must be given as `key: value`")

    for {k, _} <- kv,
        not List.keymember?(info.fields, k, 0),
        do: unsupported(line, "%#{inspect(mod)}{} has no field `#{k}`")

    {base_t, st} =
      case base do
        nil ->
          {nil, st}

        _ ->
          {{t, _}, st} = typed!(base, env, st, {:struct, mod})
          {t, st}
      end

    {args, st} =
      Enum.map_reduce(info.fields, st, fn {f, fs}, st ->
        cond do
          Keyword.has_key?(kv, f) ->
            {{t, s}, st} = expr(Keyword.fetch!(kv, f), env, st)
            {cast!(t, s, fs, line, "field `#{f}` of %#{inspect(mod)}{}"), st}

          base_t ->
            {"(#{Structs.selector(mod, f)} #{base_t})", st}

          true ->
            default = Map.fetch!(info.defaults, f)

            missing = fn ->
              unsupported(
                line,
                "field `#{f}` of %#{inspect(mod)}{} must be given: its default #{inspect(default)} is outside the subset"
              )
            end

            unless simple_value?(default), do: missing.()
            {{t, s}, st} = expr(Macro.escape(default), env, st)
            {coerce(t, s, fs) || missing.(), st}
        end
      end)

    term =
      if args == [],
        do: Structs.ctor(mod),
        else: "(#{Structs.ctor(mod)} #{Enum.join(args, " ")})"

    {{term, {:struct, mod}}, st}
  end

  defp field_patterns(mod, kv, t, env, bound, line) do
    {:ok, info} = Structs.info(mod)

    Enum.reduce(kv, [{[], env, bound}], fn {f, p}, alts ->
      case List.keyfind(info.fields, f, 0) do
        {^f, fs} ->
          then_match(alts, &pattern(p, {"(#{Structs.selector(mod, f)} #{t})", fs}, &1, &2, line))

        nil ->
          [{["false"], env, bound}]
      end
    end)
  end

  # Datatypes the queries mention (structs, tuples, unions), each after the
  # datatypes it is built from, and the atom literals they use.
  defp datatypes(tr, notes, line) do
    roots =
      (Enum.reject(notes, &match?({:atom_lit, _}, &1)) ++
         Enum.map(tr.decls, &elem(&1, 1)) ++ Enum.map(tr.struct_mods, &{:struct, &1}))
      |> Enum.map(&Sort.ground/1)
      |> Enum.uniq()

    {order, _} = Enum.reduce(roots, {[], MapSet.new()}, &visit(&1, &2, [], line))
    atoms = for({:atom_lit, a} <- notes, do: a) |> Enum.sort()
    %{datatypes: Enum.reverse(order), atoms: atoms}
  end

  defp visit(sort, {order, seen} = acc, path, line) do
    cond do
      sort in seen ->
        acc

      match?({:struct, _}, sort) ->
        {:struct, mod} = sort

        if mod in path,
          do: unsupported(line, "%#{inspect(mod)}{} refers to itself, which is not supported")

        info =
          case Structs.info(mod) do
            {:ok, info} -> info
            {:error, reason} -> unsupported(line, reason)
          end

        {order, seen} =
          info.fields
          |> Enum.map(&elem(&1, 1))
          |> Enum.reduce({order, MapSet.put(seen, sort)}, &visit(&1, &2, [mod | path], line))

        {[{:struct, info} | order], seen}

      match?({:list, _}, sort) ->
        visit(elem(sort, 1), acc, path, line)

      match?({:dmap, _, _}, sort) ->
        sort |> Sort.children() |> Enum.reduce(acc, &visit(&1, &2, path, line))

      match?({kind, _} when kind in [:tuple, :union, :rec], sort) ->
        {order, seen} =
          sort
          |> Sort.children()
          |> Enum.reduce({order, MapSet.put(seen, sort)}, &visit(&1, &2, path, line))

        {[{:sort, sort} | order], seen}

      true ->
        acc
    end
  end

  defp fresh(st, sort) do
    name = "|r_#{st.counter}|"
    st = %{st | counter: st.counter + 1, decls: [{name, sort} | st.decls]}
    {name, well_formed(st, name, sort)}
  end

  # -- contracts ---------------------------------------------------------------

  # Contract clauses are translated in order; each one is checked for
  # well-definedness (e.g. division by zero) assuming the earlier ones hold.
  defp contract_list(exprs, env, st, base_path) do
    {mode, path} = {st.mode, st.path}

    {terms, st} =
      Enum.reduce(exprs, {[], st}, fn e, {acc, st} ->
        st = %{st | mode: :contract, path: base_path ++ Enum.reverse(acc)}
        {{t, _}, st} = bool!(e, env, st)
        {[t | acc], st}
      end)

    {Enum.reverse(terms), %{st | mode: mode, path: path}}
  end

  # Contracts of a callee, instantiated with the call's arguments. Goals are
  # dropped: their well-definedness is checked when the callee is verified.
  defp callsite(exprs, env, st, check \\ &bool!/3) do
    mode = st.mode

    {terms, st} =
      Enum.map_reduce(exprs, %{st | mode: :callsite}, fn e, st ->
        {{t, _}, st} = check.(e, env, st)
        {t, st}
      end)

    {terms, %{st | mode: mode}}
  end

  # -- parameter sorts ---------------------------------------------------------

  defp param_sorts(spec) do
    spec.params
    |> Enum.with_index()
    |> Enum.map(fn {name, i} ->
      from_spec =
        case spec_param(spec, i) do
          nil -> []
          s -> [s]
        end

      sorts =
        for cl <- spec.clauses,
            s <- pattern_sorts(Enum.at(cl.args, i), cl.guards, cl.line),
            uniq: true,
            do: s

      # Elixir's inferred type fills in what the code and @spec leave open:
      # no type at all, or an unknown list element type.
      known = sorts ++ from_spec
      joined = Enum.reduce(known, :any, &Sort.join(&2, &1))

      inferred =
        if known == [] or Sort.ground(joined) != joined do
          case Inferred.param(spec.module, spec.name, spec.arity, i) |> inferred_sort() do
            nil -> []
            s -> if known == [] or Sort.unify(joined, s) != :error, do: [s], else: []
          end
        else
          []
        end

      case known ++ inferred do
        [] ->
          unsupported(
            spec.line,
            "cannot infer the type of parameter `#{name}` of #{fa(spec)}; " <>
              "add a @spec or an is_integer/1, is_boolean/1 or is_list/1 guard"
          )

        sorts ->
          Enum.reduce(sorts, :any, &Sort.join(&2, &1))
          |> then(fn sort ->
            if match?({:union, _}, sort) and Sort.contains_range?(sort) do
              unsupported(
                spec.line,
                "parameter `#{name}` of #{fa(spec)} is a range or a value of another type"
              )
            end

            if Sort.ground(sort) != sort do
              unsupported(
                spec.line,
                "cannot infer the element type of parameter `#{name}` of #{fa(spec)}; add a @spec"
              )
            end

            {name, sort}
          end)
      end
    end)
  end

  defp pattern_sorts([], _g, _l), do: [{:list, :any}]

  defp pattern_sorts(list, g, l) when is_list(list) do
    {h, rest} = uncons(list)

    elem =
      case pattern_sorts(h, g, l) do
        [s | _] -> s
        [] -> :any
      end

    [{:list, elem} | pattern_sorts(rest, g, l)]
  end

  defp pattern_sorts({op, _, args}, _g, _l) when op in [:.., :..//] and length(args) in [2, 3],
    do: [:range]

  defp pattern_sorts({:%, _, [mod, _]}, _g, _l) when is_atom(mod), do: [struct_sort(mod)]
  defp pattern_sorts(n, _g, _l) when is_integer(n), do: [:int]
  defp pattern_sorts({:-, _, [n]}, _g, _l) when is_integer(n), do: [:int]
  defp pattern_sorts(b, _g, _l) when is_boolean(b), do: [:bool]
  defp pattern_sorts(a, _g, _l) when is_atom(a), do: [:atom]
  defp pattern_sorts({a, b}, g, l), do: tuple_sorts([a, b], g, l)
  defp pattern_sorts({:{}, _, es}, g, l) when is_list(es), do: tuple_sorts(es, g, l)
  defp pattern_sorts({:=, _, [a, b]}, g, l), do: pattern_sorts(a, g, l) ++ pattern_sorts(b, g, l)

  defp pattern_sorts({:\\, _, _}, _g, l),
    do: unsupported(l, "default arguments are not supported")

  defp pattern_sorts({v, _, ctx}, guards, _l) when is_atom(v) and is_atom(ctx) do
    {_, acc} =
      Macro.prewalk(guards, [], fn
        {:is_integer, _, [{^v, _, c}]} = n, acc when is_atom(c) ->
          {n, [:int | acc]}

        {:is_boolean, _, [{^v, _, c}]} = n, acc when is_atom(c) ->
          {n, [:bool | acc]}

        {:is_list, _, [{^v, _, c}]} = n, acc when is_atom(c) ->
          {n, [{:list, :any} | acc]}

        {:is_atom, _, [{^v, _, c}]} = n, acc when is_atom(c) ->
          {n, [{:union, [:atom, :bool]} | acc]}

        {:is_nil, _, [{^v, _, c}]} = n, acc when is_atom(c) ->
          {n, [:atom | acc]}

        {:is_struct, _, [{^v, _, c}, mod]} = n, acc when is_atom(c) and is_atom(mod) ->
          {n, [struct_sort(mod) | acc]}

        n, acc ->
          {n, acc}
      end)

    acc
  end

  defp pattern_sorts(_, _g, _l), do: []

  defp tuple_sorts(elems, g, l) do
    sorts =
      Enum.map(elems, fn e ->
        case pattern_sorts(e, g, l) do
          [] -> nil
          ss -> Enum.reduce(ss, :any, &Sort.join(&2, &1))
        end
      end)

    if nil in sorts, do: [], else: [{:tuple, sorts}]
  end

  # -- helpers -----------------------------------------------------------------

  defp goal(st, cond, desc, line) do
    case st.mode do
      :guard ->
        unsupported(line, "partial operation in a guard: #{desc}")

      :lambda ->
        unsupported(line, "partial operation in an anonymous function: #{desc}")

      :callsite ->
        st

      _ ->
        # Snapshot the call facts known *so far*: a goal must not use the
        # postcondition of a call made at or after it (that would let a
        # self-call's termination goal be discharged by its own result).
        g = %{
          kind: :valid,
          path: st.path,
          assumptions: Enum.reverse(st.assumptions),
          cond: cond,
          desc: desc,
          line: line || st.spec.line
        }

        %{st | goals: [g | st.goals]}
    end
  end

  defp in_path(st, conds, fun) do
    path = st.path
    {res, st} = fun.(%{st | path: path ++ conds})
    {res, %{st | path: path}}
  end

  defp int!(e, env, st), do: typed!(e, env, st, :int)
  defp bool!(e, env, st), do: typed!(e, env, st, :bool)
  defp list!(e, env, st), do: typed!(e, env, st, {:list, :any})

  defp typed!(e, env, st, want) do
    {{t, s}, st} = expr(e, env, st)

    case Sort.unify(s, want) do
      {:ok, u} ->
        {{Sort.cast(t, s, u), u}, st}

      :error ->
        hint =
          if match?({:union, _}, s),
            do: "; narrow it first with `case` or a guard such as is_integer/1",
            else: ""

        unsupported(
          line_of(e) || st.spec.line,
          "expected `#{src(e)}` to be #{Sort.show(want)}, got #{Sort.show(s)}#{hint}"
        )
    end
  end

  defp cast!(t, from, to, line, what) do
    coerce(t, from, to) ||
      unsupported(line, "#{what} is #{Sort.show(from)}, expected #{Sort.show(to)}")
  end

  # The term `t` of sort `from` as a term of sort `to`, or nil: fills in an
  # unknown list element type, or injects into a union.
  defp coerce(t, from, to) do
    case Sort.unify(from, to) do
      {:ok, ^to} -> Sort.cast(t, from, to)
      {:ok, _} -> nil
      :error -> inject(t, from, to)
    end
  end

  defp inject(t, {:union, fms} = from, {:union, _} = to) do
    if Sort.subsort?(from, to) do
      wrap = fn m ->
        "(#{Sort.union_ctor(to, Sort.member_for(m, to))} (#{Sort.union_sel(from, m)} #{t}))"
      end

      [last | rest] = Enum.reverse(fms)

      Enum.reduce(rest, wrap.(last), fn m, acc ->
        "(ite #{Sort.is(Sort.union_ctor(from, m), t)} #{wrap.(m)} #{acc})"
      end)
    end
  end

  # A map with fixed keys passed where a dynamic map is expected.
  defp inject(t, {:rec, fs} = r, {:dmap, ks, vs} = d) do
    Enum.reduce_while(fs, Sort.empty_dmap(d), fn {k, s}, acc ->
      with kt when kt != nil <- coerce(Sort.atom_const(k), :atom, ks),
           vt when vt != nil <- coerce("(#{Sort.rec_sel(r, k)} #{t})", s, vs) do
        {:cont, "(store #{acc} #{kt} (some #{vt}))"}
      else
        _ -> {:halt, nil}
      end
    end)
  end

  defp inject(t, {:tuple, a} = from, {:tuple, b} = to) when length(a) == length(b) do
    args =
      [a, b, 0..(length(a) - 1)//1]
      |> Enum.zip()
      |> Enum.map(fn {x, y, i} -> coerce("(#{Sort.tuple_sel(from, i)} #{t})", x, y) end)

    cond do
      nil in args -> nil
      args == [] -> Sort.tuple_ctor(to)
      true -> "(#{Sort.tuple_ctor(to)} #{Enum.join(args, " ")})"
    end
  end

  defp inject(t, from, {:union, _} = to) do
    case Sort.member_for(from, to) do
      nil -> nil
      m -> "(#{Sort.union_ctor(to, m)} #{Sort.cast(t, from, m)})"
    end
  end

  defp inject(_t, _from, _to), do: nil

  # Equality of two values whose sorts may differ: values of different sorts
  # are different, and unions compare member by member.
  defp eq({t1, s1}, {t2, s2}) do
    case Sort.unify(s1, s2) do
      {:ok, s} ->
        "(= #{Sort.cast(t1, s1, s)} #{Sort.cast(t2, s2, s)})"

      :error ->
        conds =
          for m1 <- Sort.members(s1),
              m2 <- Sort.members(s2),
              kind(m1) == kind(m2),
              not different_keys?(m1, m2) do
            case Sort.unify(m1, m2) do
              {:ok, u} ->
                {c1, v1} = view(t1, s1, m1)
                {c2, v2} = view(t2, s2, m2)
                and_([c1, c2, "(= #{Sort.cast(v1, m1, u)} #{Sort.cast(v2, m2, u)})"])

              :error ->
                unsupported(nil, "comparing #{Sort.show(m1)} with #{Sort.show(m2)}")
            end
          end

        or_(conds)
    end
  end

  defp view(t, {:union, _} = u, m),
    do: {Sort.is(Sort.union_ctor(u, m), t), "(#{Sort.union_sel(u, m)} #{t})"}

  defp view(t, _s, _m), do: {"true", t}

  defp different_keys?({:rec, a}, {:rec, b}), do: Keyword.keys(a) != Keyword.keys(b)
  defp different_keys?(_, _), do: false

  defp kind({:list, _}), do: :list
  defp kind({:tuple, ss}), do: {:tuple, length(ss)}
  defp kind({:rec, _}), do: :map
  defp kind({:dmap, _, _}), do: :map
  defp kind(s), do: s

  defp tuple(elems, env, st) do
    {vals, st} = Enum.map_reduce(elems, st, &expr(&1, env, &2))
    sorts = Enum.map(vals, fn {_, s} -> Sort.ground(s) end)

    if Enum.any?(sorts, &Sort.contains_range?/1),
      do: unsupported(st.spec.line, "tuples of ranges are not supported")

    ts = {:tuple, sorts}
    args = Enum.zip_with(vals, sorts, fn {t, s}, g -> " " <> Sort.cast(t, s, g) end)

    term =
      if args == [], do: Sort.tuple_ctor(ts), else: "(#{Sort.tuple_ctor(ts)}#{Enum.join(args)})"

    {{term, ts}, st}
  end

  defp test_matches?(op, extra, sort) do
    case {op, sort} do
      {op, :int} when op in [:is_integer, :is_number] -> true
      {op, :bool} when op in [:is_boolean, :is_atom] -> true
      {:is_atom, :atom} -> true
      {:is_list, {:list, _}} -> true
      {:is_tuple, {:tuple, _}} -> true
      {:is_map, {k, _}} when k in [:rec, :struct] -> true
      {:is_map, {:dmap, _, _}} -> true
      {:is_map, :range} -> true
      {:is_struct, :range} -> extra in [[], [Range]]
      {:is_struct, {:struct, m}} -> extra in [[], [m]]
      _ -> false
    end
  end

  # After a type test such as `is_integer(x)` holds, a variable bound to a
  # union is the member the test picks (when it picks exactly one).
  defp narrow(env, {op, _, [a, b]}) when op in [:and, :&&], do: env |> narrow(a) |> narrow(b)

  defp narrow(env, {op, _, [{v, _, ctx} | extra]})
       when op in @type_tests and is_atom(v) and is_atom(ctx) do
    with {t, {:union, ms} = u} <- env[v],
         [m] <- Enum.filter(ms, &test_matches?(op, extra, &1)) do
      Map.put(env, v, {"(#{Sort.union_sel(u, m)} #{t})", m})
    else
      _ -> env
    end
  end

  defp narrow(env, _cond), do: env

  # -- maps --------------------------------------------------------------------

  defp rec_term(fields) do
    r = {:rec, Enum.map(fields, fn {k, {_, s}} -> {k, Sort.ground(s)} end)}

    args =
      Enum.map_join(Enum.zip(fields, elem(r, 1)), "", fn {{_, {t, s}}, {_, g}} ->
        " " <> Sort.cast(t, s, g)
      end)

    if fields == [],
      do: {Sort.rec_ctor(r), r},
      else: {"(#{Sort.rec_ctor(r)}#{args})", r}
  end

  defp rec_field!({t, {:rec, fs} = r}, k, line) do
    case Keyword.fetch(fs, k) do
      {:ok, s} -> {"(#{Sort.rec_sel(r, k)} #{t})", s}
      :error -> unsupported(line, "#{Sort.show(r)} has no key #{inspect(k)}")
    end
  end

  # Map.put/3 on fixed keys: the key's type may change, or the key be new.
  defp rec_put({t, {:rec, fs} = r}, k, val) do
    fields = Enum.map(fs, fn {f, s} -> {f, {"(#{Sort.rec_sel(r, f)} #{t})", s}} end)
    rec_term(fields |> Keyword.put(k, val) |> Enum.sort())
  end

  defp rec_delete({t, {:rec, fs} = r}, k) do
    fields = for {f, s} <- fs, f != k, do: {f, {"(#{Sort.rec_sel(r, f)} #{t})", s}}
    rec_term(fields)
  end

  defp map_key!({t, s}, {:dmap, ks, _} = d, line) do
    coerce(t, s, ks) ||
      unsupported(line, "a key of type #{Sort.show(s)} in a map #{Sort.show(d)}")
  end

  defp map_store({m, {:dmap, _, vs} = d}, key, {vt, vsort}, line) do
    v =
      coerce(vt, vsort, vs) ||
        unsupported(line, "a value of type #{Sort.show(vsort)} in a map #{Sort.show(d)}")

    "(store #{m} #{map_key!(key, d, line)} (some #{v}))"
  end

  defp map_has({m, {:dmap, _, vs} = d}, key, line),
    do: "(not (= (select #{m} #{map_key!(key, d, line)}) #{Sort.none(vs)}))"

  # The value at `key`, with a goal that it is there (no KeyError).
  defp map_fetch!({m, {:dmap, _, vs} = d} = map, key, ast, st, line) do
    st = goal(st, map_has(map, key, line), "key exists in `#{src(ast)}` (no KeyError)", line)
    {{"(val (select #{m} #{map_key!(key, d, line)}))", vs}, st}
  end

  defp map_call(f, [m, k | rest] = args, ast, env, st, line) do
    {{t, s}, st} = expr(m, env, st)
    map = {t, s}

    case s do
      {:rec, _} ->
        unless is_atom(k),
          do: unsupported(line, "`#{src(ast)}` needs a literal atom key on #{Sort.show(s)}")

        rec_call(f, map, k, rest, env, st, line)

      {:dmap, _, vs} ->
        {key, st} = expr(k, env, st)

        case {f, rest} do
          {:fetch!, []} ->
            map_fetch!(map, key, ast, st, line)

          {:has_key?, []} ->
            {{map_has(map, key, line), :bool}, st}

          {:put, [v]} ->
            {val, st} = expr(v, env, st)
            {{map_store(map, key, val, line), s}, st}

          {:delete, []} ->
            {{"(store #{t} #{map_key!(key, s, line)} #{Sort.none(vs)})", s}, st}

          {:get, default} ->
            {{dt, ds}, st} =
              case default do
                [] -> {{Sort.atom_const(nil), :atom}, st}
                [d] -> expr(d, env, st)
              end

            r = Sort.ground(Sort.join(vs, ds))

            value =
              cast!("(val (select #{t} #{map_key!(key, s, line)}))", vs, r, line, "the value")

            dflt = cast!(dt, ds, r, line, "the default of `#{src(ast)}`")
            {{"(ite #{map_has(map, key, line)} #{value} #{dflt})", r}, st}
        end

      _ ->
        unsupported(line, "`#{src(ast)}` needs a map, got #{Sort.show(s)} (#{length(args)} args)")
    end
  end

  defp rec_call(f, {_, {:rec, fs}} = map, k, rest, env, st, line) do
    case {f, rest} do
      {:fetch!, []} ->
        {rec_field!(map, k, line), st}

      {:has_key?, []} ->
        {{to_string(Keyword.has_key?(fs, k)), :bool}, st}

      {:put, [v]} ->
        {val, st} = expr(v, env, st)
        {rec_put(map, k, val), st}

      {:delete, []} ->
        {rec_delete(map, k), st}

      {:get, default} ->
        cond do
          Keyword.has_key?(fs, k) -> {rec_field!(map, k, line), st}
          default == [] -> {{Sort.atom_const(nil), :atom}, st}
          true -> expr(hd(default), env, st)
        end
    end
  end

  defp simple_value?(v) when is_integer(v) or is_atom(v), do: true
  defp simple_value?(v) when is_list(v), do: Enum.all?(v, &simple_value?/1)
  defp simple_value?(v) when is_tuple(v), do: v |> Tuple.to_list() |> Enum.all?(&simple_value?/1)
  defp simple_value?(_), do: false

  defp unname({:"::", _, [{_, _, ctx}, type]}) when is_atom(ctx), do: type
  defp unname(type), do: type

  defp spec_types(%{types: %{params: ps, result: r}}), do: {ps || [], r}
  defp spec_types(_), do: {[], nil}

  # The @spec type conditions of some `{term, sort}` values beyond their sorts.
  defp type_preds(vals, types) do
    vals
    |> Enum.with_index()
    |> Enum.flat_map(fn {{t, s}, i} ->
      if i < length(types), do: [elem(Sort.type_pred(t, s, Enum.at(types, i)), 0)], else: []
    end)
    |> Enum.reject(&(&1 == "true"))
  end

  defp use_fun(st, kind, sort), do: %{st | funs: MapSet.put(st.funs, {kind, sort})}
  # Facts are about ground terms. Inside an anonymous function the terms
  # mention its bound parameter, so no fact can be stated there.
  defp fact(%{mode: :lambda} = st, _f), do: st
  defp fact(st, f), do: %{st | facts: MapSet.put(st.facts, f)}

  # `length(t)`, together with the fact that it is non-negative.
  defp len_term(st, t, sort) do
    term = "(#{fun_name(:len, sort)} #{t})"
    {term, st |> use_fun(:len, sort) |> fact("(>= #{term} 0)")}
  end

  defp list_in({:in, meta, [_, l]} = ast, {tx, sx}, {tl, sl}, st) do
    e =
      case Sort.unify(sl, {:list, :any}) do
        {:ok, {:list, e}} -> e
        :error -> unsupported(line_of(l) || meta[:line], "`#{src(l)}` is not a list or a range")
      end

    {:list, ge} =
      s =
      case Sort.unify(sx, e) do
        {:ok, u} -> Sort.ground({:list, u})
        :error -> unsupported(meta[:line], "`#{src(ast)}` compares values of different types")
      end

    {term, st} = mem_term(st, Sort.cast(tx, sx, ge), Sort.cast(tl, sl, s), s)
    {{term, :bool}, st}
  end

  # `x in r` for a range: within bounds and on a step.
  defp range_mem(x, r) do
    {f, l, st} = {"(rfirst #{r})", "(rlast #{r})", "(rstep #{r})"}

    "(and (or (and (> #{st} 0) (<= #{f} #{x}) (<= #{x} #{l})) " <>
      "(and (< #{st} 0) (<= #{l} #{x}) (<= #{x} #{f}))) " <>
      "(= (ex_rem (- #{x} #{f}) #{st}) 0))"
  end

  # Range.size/1: 0 for an empty range, else div(last - first, step) + 1.
  defp range_size(r) do
    {f, l, st} = {"(rfirst #{r})", "(rlast #{r})", "(rstep #{r})"}

    "(ite (or (and (> #{st} 0) (> #{f} #{l})) (and (< #{st} 0) (< #{f} #{l}))) 0 " <>
      "(+ (ex_div (- #{l} #{f}) #{st}) 1))"
  end

  # Values that are ranges always have a non-zero step.
  defp well_formed(st, t, :range), do: fact(st, "(not (= (rstep #{t}) 0))")
  defp well_formed(st, _t, _sort), do: st

  # Turns `fn x -> body end` (or `&(...&1...)`) into a recursive SMT predicate
  # over a list: `all?` (every element satisfies the body) or `any?`. Variables
  # the body uses from outside become extra arguments. Returns the predicate
  # `%{name, op, captured: [terms]}`.
  defp predicate(op, fun, {:list, elem} = list_sort, env, st, line, ast) do
    {param, body} = lambda!(fun, line, ast)

    captured =
      body
      |> Macro.prewalk([], fn
        {v, _, ctx} = n, acc when is_atom(v) and is_atom(ctx) and v != param ->
          {n, if(Map.has_key?(env, v), do: [v | acc], else: acc)}

        n, acc ->
          {n, acc}
      end)
      |> elem(1)
      |> Enum.uniq()
      |> Enum.sort()

    lenv =
      captured
      |> Enum.with_index()
      |> Map.new(fn {v, i} -> {v, {"|c_#{i}|", elem(env[v], 1)}} end)
      |> Map.put(param, {"|e|", elem})

    {mode, path} = {st.mode, st.path}
    {{p, _}, st} = bool!(body, lenv, %{st | mode: :lambda, path: []})
    st = %{st | mode: mode, path: path}

    l = Sort.smt(list_sort)

    params =
      Enum.map_join(captured, "", fn v ->
        {c, sort} = lenv[v]
        " (#{c} #{Sort.smt(sort)})"
      end)

    args = Enum.map_join(captured, "", &" #{elem(lenv[&1], 0)}")
    {empty, join} = if op == :all?, do: {"true", "and"}, else: {"false", "or"}
    captured_terms = Enum.map(captured, &elem(env[&1], 0))

    # The same function written twice (say in a callee's `ensures` and in the
    # caller's) must be the same predicate: Z3 cannot prove two recursive
    # definitions equal without induction.
    key = {op, l, params, p}

    case st.pred_names do
      %{^key => name} ->
        {%{name: name, op: op, captured: captured_terms}, st}

      _ ->
        name = "|#{op}_#{map_size(st.pred_names)}|"

        definition =
          "(define-fun-rec #{name} ((|xs| #{l})#{params}) Bool " <>
            "(ite (= |xs| (as lnil #{l})) #{empty} " <>
            "(#{join} (let ((|e| (lhd |xs|))) #{p}) (#{name} (ltl |xs|)#{args}))))\n"

        st = %{st | preds: [definition | st.preds], pred_names: Map.put(st.pred_names, key, name)}
        {%{name: name, op: op, captured: captured_terms}, st}
    end
  end

  # `pred(l)`; over an `a ++ b` built by this translation, also assert
  # `all?(a ++ b) == (all?(a) and all?(b))` (`or` for any?), recursively.
  defp pred_term(st, pred, l) do
    term = "(#{pred.name} #{l}#{Enum.map_join(pred.captured, "", &" #{&1}")})"

    case Map.fetch(st.apps, l) do
      {:ok, {a, b}} ->
        {{ta, _}, st} = pred_term(st, pred, a)
        {{tb, _}, st} = pred_term(st, pred, b)
        join = if pred.op == :all?, do: "and", else: "or"
        {{term, :bool}, fact(st, "(= #{term} (#{join} #{ta} #{tb}))")}

      :error ->
        {{term, :bool}, st}
    end
  end

  defp lambda!({:fn, _, [{:->, _, [[{v, _, ctx}], body]}]}, _line, _ast)
       when is_atom(v) and is_atom(ctx),
       do: {v, body}

  defp lambda!({:&, _, [body]}, line, ast) when not is_integer(body) do
    body =
      Macro.prewalk(body, fn
        {:&, _, [1]} ->
          {:__vex_arg__, [], nil}

        {:&, _, [n]} when is_integer(n) ->
          unsupported(line, "`&#{n}` in `#{src(ast)}`: the function takes one argument")

        other ->
          other
      end)

    {:__vex_arg__, body}
  end

  defp lambda!(_fun, line, ast),
    do:
      unsupported(
        line,
        "`#{src(ast)}` needs `fn x -> ... end` or `&(...)` with one plain argument"
      )

  # `x in l`. When `l` is an `a ++ b` built by this translation, also assert
  # `x in a ++ b == (x in a or x in b)`, recursively.
  defp mem_term(st, x, l, sort) do
    term = "(#{fun_name(:mem, sort)} #{x} #{l})"
    st = use_fun(st, :mem, sort)

    case Map.fetch(st.apps, l) do
      {:ok, {a, b}} ->
        {ma, st} = mem_term(st, x, a, sort)
        {mb, st} = mem_term(st, x, b, sort)
        {term, fact(st, "(= #{term} (or #{ma} #{mb}))")}

      :error ->
        {term, st}
    end
  end

  # `((_ is lnil) t)` is ambiguous to Z3 once two instances of the parametric
  # `Lst` appear in a query, so compare against a sort-annotated nil instead.
  defp is_nil(t, list_sort), do: "(= #{t} (as lnil #{Sort.smt(list_sort)}))"

  # Splits a non-empty list AST (`[a, b]`, `[a | t]`) into head and tail AST.
  defp uncons([{:|, _, [h, t]}]), do: {h, t}
  defp uncons([h | rest]), do: {h, rest}

  # Only the sort of an inferred type is used (see `Vex.Inferred`); nil for
  # none, or for one with ranges (inference reports them as plain maps).
  defp inferred_sort(nil), do: nil

  defp inferred_sort(type) do
    case Sort.from_type(type) do
      nil -> nil
      s -> if Sort.contains_range?(s), do: nil, else: s
    end
  end

  # A missing type is nil, which is also the typespec of the atom `nil`.
  defp spec_param(%{types: %{params: ps}}, i) when is_list(ps) and i < length(ps),
    do: ps |> Enum.at(i) |> Sort.from_type()

  defp spec_param(_, _), do: nil

  defp spec_result(%{types: %{result: r}}) when r != nil,
    do: with(s when s != nil <- Sort.from_type(r), do: Sort.ground(s))

  defp spec_result(_), do: nil

  defp int_lit(n) when n >= 0, do: Integer.to_string(n)
  defp int_lit(n), do: "(- #{-n})"

  def and_(xs) do
    case Enum.reject(xs, &(&1 == "true")) do
      [] -> "true"
      [x] -> x
      xs -> "(and #{Enum.join(xs, " ")})"
    end
  end

  defp or_(xs) do
    cond do
      "true" in xs -> "true"
      xs == [] -> "false"
      match?([_], xs) -> hd(xs)
      true -> "(or #{Enum.join(xs, " ")})"
    end
  end

  defp neg("true"), do: "false"
  defp neg("false"), do: "true"
  defp neg(t), do: "(not #{t})"

  defp unsupported(line, reason), do: throw({:vex_unsupported, reason, line})

  defp src(ast), do: ast |> Macro.to_string() |> String.replace(~r/\s+/, " ")
  defp line(ast), do: line_of(ast)
  defp line_of({_, meta, _}) when is_list(meta), do: meta[:line]
  defp line_of(_), do: nil
  defp fa(spec), do: "#{spec.name}/#{spec.arity}"
end
