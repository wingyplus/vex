defmodule Vex.SolverError do
  defexception [:message]
end

defmodule Vex.Solver do
  @moduledoc false
  # Builds SMT-LIB scripts for single goals and runs them through Z3.

  alias Vex.{Sort, Translator}

  @default_timeout 10_000

  def script(tr, goal) do
    decls = Enum.map_join(tr.decls, "\n", fn {c, s} -> "(declare-const #{c} #{Sort.smt(s)})" end)
    assumptions = Enum.map_join(goal.assumptions, "\n", &"(assert #{&1})")
    path = Enum.map_join(goal.path, "\n", &"(assert #{&1})")

    query =
      case goal.kind do
        :valid ->
          values =
            case tr.params do
              [] ->
                ""

              ps ->
                "(get-value (#{Enum.map_join(ps, " ", fn {n, _} -> Translator.param_const(n) end)}))\n"
            end

          "(assert (not #{goal.cond}))\n(check-sat)\n" <> values

        :satisfiable ->
          "(assert #{goal.cond})\n(check-sat)\n"
      end

    defs = Enum.map_join(tr.funs, "", &Translator.fun_def/1)
    facts = Enum.map_join(tr.facts, "\n", &"(assert #{&1})")

    # Any list element type still unknown at this point is unconstrained, so
    # grounding it to Int does not change the meaning of the query.
    Sort.ground_term("""
    ; #{String.replace(goal.desc, "\n", " ")}
    (set-option :produce-models true)
    #{Translator.prelude()}
    #{defs}
    #{decls}
    #{facts}
    #{assumptions}
    #{path}
    #{query}\
    """)
  end

  @doc """
  Runs a script. Returns `:sat`, `{:sat, model}`, `:unsat`, `:unknown`, or
  `{:error, output}`.
  """
  def run(script, opts) do
    exe = executable!(opts)
    timeout = Keyword.get(opts, :timeout, @default_timeout)
    file = Path.join(System.tmp_dir!(), "vex-#{System.unique_integer([:positive])}.smt2")
    File.write!(file, script)

    try do
      {out, _status} = System.cmd(exe, ["-smt2", "-t:#{timeout}", file], stderr_to_stdout: true)

      case String.split(out, "\n", parts: 2) do
        ["unsat" | _] -> :unsat
        ["sat", rest] -> {:sat, parse_values(rest)}
        ["sat"] -> {:sat, []}
        [line | _] when line in ["unknown", "timeout"] -> :unknown
        _ -> {:error, String.trim(out)}
      end
    after
      File.rm(file)
    end
  end

  def executable!(opts) do
    opts[:solver] || System.get_env("Z3_EXE") || System.find_executable("z3") ||
      raise Vex.SolverError,
        message: "z3 not found: install it, put it on PATH, set Z3_EXE, or pass --solver"
  end

  # Parses `((|p_x| 3) (|p_xs| (lcons 1 lnil)))` into [{"x", "3"}, {"xs", "[1]"}].
  defp parse_values(out) do
    tokens = ~r/\(|\)|\|[^|]*\||[^\s()|]+/ |> Regex.scan(out) |> List.flatten()

    case tokens do
      ["(" | _] ->
        {pairs, _} = parse(tokens)

        for [<<"|p_", name::binary>>, value] <- pairs,
            do: {String.trim_trailing(name, "|"), inspect(value(value), charlists: :as_lists)}

      _ ->
        []
    end
  end

  defp parse(["(" | rest]), do: parse_list(rest, [])
  defp parse([atom | rest]), do: {atom, rest}

  defp parse_list([")" | rest], acc), do: {Enum.reverse(acc), rest}
  defp parse_list([], acc), do: {Enum.reverse(acc), []}

  defp parse_list(tokens, acc) do
    {x, rest} = parse(tokens)
    parse_list(rest, [x | acc])
  end

  defp value("true"), do: true
  defp value("false"), do: false
  defp value("lnil"), do: []
  defp value(["as", "lnil", _]), do: []
  defp value(["-", n]), do: -value(n)
  defp value(["lcons", h, t]), do: [value(h) | value(t)]
  defp value(["rng", f, l, st]), do: Range.new(value(f), value(l), value(st))

  defp value(atom) when is_binary(atom) do
    case Integer.parse(atom) do
      {n, ""} -> n
      _ -> atom
    end
  end

  defp value(other), do: other
end
