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

  def verify(module, opts) do
    unless Code.ensure_loaded?(module) and function_exported?(module, :__vex__, 0) do
      raise ArgumentError, "#{inspect(module)} does not `use Vex`"
    end

    specs = module.__vex__()
    by_key = Map.new(specs, &{&1.key, &1})
    {order, cyclic} = order(specs, by_key)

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
              skip(spec, "calls #{fmt(skipped_callee)}, which is skipped", spec.line)

            true ->
              run(spec, sigs, results, opts)
          end

        sigs =
          case result do
            {%Result{status: :skipped}, _} -> sigs
            {_, sig} -> Map.put(sigs, key, sig)
          end

        {Map.put(results, key, elem(result, 0)), sigs}
      end)

    Enum.map(specs, &results[&1.key])
  end

  defp run(spec, sigs, results, opts) do
    case Translator.function(spec, sigs) do
      {:skip, reason, line} ->
        skip(spec, reason, line)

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
          for key <- tr.calls, not match?(%Result{status: :proved}, results[key]), do: fmt(key)

        result = %Result{base(spec) | status: status, goals: goals, assumes: Enum.sort(assumes)}
        {result, %{spec: spec, params: tr.params, result: tr.result_sort}}
    end
  end

  defp check(spec, tr, goal, i, opts) do
    script = Solver.script(tr, goal)

    if dir = opts[:emit_smt] do
      File.mkdir_p!(dir)
      file = "#{inspect(spec.module)}.#{spec.name}_#{spec.arity}.#{i}.smt2"
      File.write!(Path.join(dir, file), script)
    end

    {status, cex, message} =
      case {goal.kind, Solver.run(script, Keyword.put(opts, :structs, tr.structs))} do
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

  # Callees first, using the local call graph. Returns the order and the set
  # of functions in mutually recursive cycles.
  defp order(specs, by_key) do
    g = :digraph.new()

    try do
      Enum.each(specs, &:digraph.add_vertex(g, &1.key))

      for spec <- specs, callee <- callees(spec, by_key), callee != spec.key do
        :digraph.add_edge(g, spec.key, callee)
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

  defp callees(spec, by_key) do
    spec.clauses
    |> Enum.map(& &1.body)
    |> Macro.prewalk([], fn
      {:|>, _, [l, {f, m, args}]}, acc when is_list(args) ->
        {{f, m, [l | args]}, acc}

      {f, _, args} = node, acc when is_atom(f) and is_list(args) ->
        {node, [{f, length(args)} | acc]}

      node, acc ->
        {node, acc}
    end)
    |> elem(1)
    |> Enum.filter(&Map.has_key?(by_key, &1))
    |> Enum.uniq()
  end

  defp fmt({name, arity}), do: "#{name}/#{arity}"
end
