defmodule Vex.Result do
  @moduledoc """
  The verification outcome of one function.

  `status` is `:proved`, `:failed`, `:unknown` or `:skipped`. `goals` lists each
  proof obligation with its own status and, for failures, a counterexample over
  the parameters. `assumes` lists callees whose contracts were used but not
  proved.
  """
  defstruct [:module, :name, :arity, :file, :line, :status, :reason, goals: [], assumes: []]
end

defmodule Vex.Verifier do
  @moduledoc false

  alias Vex.{Result, Solver, Translator}

  @doc """
  Verifies `modules` together, so calls between them use each other's
  contracts. Vex modules they call but that are not listed are translated for
  their signatures only, and their contracts count as unproved.
  """
  def verify(modules, opts) do
    Enum.each(modules, &ensure_vex!/1)
    by_key = collect(modules)
    {order, cyclic} = order(by_key)

    {results, _sigs} =
      Enum.reduce(order, {%{}, %{}}, fn key, {results, sigs} ->
        spec = by_key[key]

        skipped_callee =
          Enum.find(callees(spec, by_key), &match?(%Result{status: :skipped}, results[&1]))

        result =
          cond do
            key in cyclic ->
              skip(spec, "mutual recursion is not supported", spec.line)

            skipped_callee ->
              skip(spec, "calls #{fmt(skipped_callee, spec)}, which is skipped", spec.line)

            true ->
              run(spec, sigs, results, Keyword.put(opts, :solve, spec.module in modules))
          end

        sigs =
          case result do
            {%Result{status: :skipped}, _} -> sigs
            {_, sig} -> Map.put(sigs, key, sig)
          end

        {Map.put(results, key, elem(result, 0)), sigs}
      end)

    for mod <- modules, spec <- mod.__vex__(), do: results[gkey(spec)]
  end

  defp ensure_vex!(module) do
    unless vex_module?(module) do
      raise ArgumentError, "#{inspect(module)} does not `use Vex`"
    end
  end

  defp vex_module?(module),
    do: Code.ensure_loaded?(module) and function_exported?(module, :__vex__, 0)

  defp gkey(spec), do: {spec.module, spec.name, spec.arity}

  # Specs of the requested modules and of every Vex module they call, keyed by
  # {module, name, arity}.
  defp collect(modules, seen \\ MapSet.new(), acc \\ %{})
  defp collect([], _seen, acc), do: acc

  defp collect([mod | rest], seen, acc) do
    if mod in seen do
      collect(rest, seen, acc)
    else
      specs = mod.__vex__()
      acc = Enum.reduce(specs, acc, &Map.put(&2, gkey(&1), &1))

      called =
        for spec <- specs,
            {m, _, _} <- calls(spec),
            m != mod and vex_module?(m),
            uniq: true,
            do: m

      collect(called ++ rest, MapSet.put(seen, mod), acc)
    end
  end

  defp run(spec, sigs, results, opts) do
    solve? = Keyword.fetch!(opts, :solve)

    case Translator.function(spec, sigs) do
      {:skip, reason, line} ->
        skip(spec, reason, line)

      {:ok, tr} when not solve? ->
        # A callee outside the requested modules: only its signature is needed.
        {%Result{base(spec) | status: :unverified}, sig(spec, tr)}

      {:ok, tr} ->
        goals =
          tr.goals
          |> Enum.with_index()
          |> Task.async_stream(fn {goal, i} -> check(spec, tr, goal, i, opts) end,
            timeout: :infinity,
            ordered: true
          )
          |> Enum.map(fn {:ok, g} -> g end)

        status =
          cond do
            Enum.any?(goals, &(&1.status == :failed)) -> :failed
            Enum.any?(goals, &(&1.status in [:unknown, :error])) -> :unknown
            true -> :proved
          end

        assumes =
          for key <- tr.calls,
              not match?(%Result{status: :proved}, results[key]),
              do: fmt(key, spec)

        result = %Result{base(spec) | status: status, goals: goals, assumes: Enum.sort(assumes)}
        {result, sig(spec, tr)}
    end
  end

  defp sig(spec, tr), do: %{spec: spec, params: tr.params, result: tr.result_sort}

  defp check(spec, tr, goal, i, opts) do
    script = Solver.script(tr, goal)

    if dir = opts[:emit_smt] do
      File.mkdir_p!(dir)
      file = "#{inspect(spec.module)}.#{spec.name}_#{spec.arity}.#{i}.smt2"
      File.write!(Path.join(dir, file), script)
    end

    {status, cex, message} =
      case {goal.kind, Solver.run(script, Keyword.put(opts, :ctors, Solver.ctors(tr)))} do
        {:valid, :unsat} -> {:proved, nil, nil}
        {:valid, {:sat, model}} -> {:failed, model, nil}
        {:satisfiable, {:sat, _}} -> {:proved, nil, nil}
        {:satisfiable, :unsat} -> {:failed, nil, nil}
        {_, :unknown} -> {:unknown, nil, nil}
        {_, {:error, out}} -> {:error, nil, out}
      end

    %{desc: goal.desc, line: goal.line, status: status, counterexample: cex, message: message}
  end

  defp skip(spec, reason, line),
    do: {%Result{base(spec) | status: :skipped, reason: reason, line: line}, nil}

  defp base(spec),
    do: %Result{
      module: spec.module,
      name: spec.name,
      arity: spec.arity,
      file: spec.file,
      line: spec.line
    }

  # Callees first. Returns the order and the set of functions in mutually
  # recursive cycles (within or across modules).
  defp order(by_key) do
    g = :digraph.new()

    try do
      Enum.each(Map.keys(by_key), &:digraph.add_vertex(g, &1))

      for {key, spec} <- by_key, callee <- callees(spec, by_key), callee != key do
        :digraph.add_edge(g, key, callee)
      end

      cyclic = g |> :digraph_utils.cyclic_strong_components() |> Enum.filter(&(length(&1) > 1))
      cg = :digraph_utils.condensation(g)

      order =
        try do
          cg |> :digraph_utils.topsort() |> Enum.reverse() |> Enum.concat()
        after
          :digraph.delete(cg)
        end

      {order, MapSet.new(List.flatten(cyclic))}
    after
      :digraph.delete(g)
    end
  end

  defp callees(spec, by_key), do: spec |> calls() |> Enum.filter(&Map.has_key?(by_key, &1))

  # Every `{module, name, arity}` a function's body calls, local or remote.
  defp calls(spec) do
    spec.clauses
    |> Enum.map(& &1.body)
    |> Macro.prewalk([], fn
      {:|>, _, [l, {f, m, args}]}, acc when is_list(args) ->
        {{f, m, [l | args]}, acc}

      {{:., _, [mod, f]}, _, args} = node, acc
      when is_atom(mod) and is_atom(f) and is_list(args) ->
        {node, [{mod, f, length(args)} | acc]}

      {f, _, args} = node, acc when is_atom(f) and is_list(args) ->
        {node, [{spec.module, f, length(args)} | acc]}

      node, acc ->
        {node, acc}
    end)
    |> elem(1)
    |> Enum.uniq()
  end

  defp fmt({mod, name, arity}, %{module: mod}), do: "#{name}/#{arity}"
  defp fmt({mod, name, arity}, _spec), do: "#{inspect(mod)}.#{name}/#{arity}"
end
