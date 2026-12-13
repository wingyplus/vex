defmodule Vex.SolverError do
  defexception [:message]
end

defmodule Vex.Solver do
  @moduledoc false
  # Builds SMT-LIB scripts for single goals and runs them through Z3.

  alias Vex.Translator

  @default_timeout 10_000

  def script(tr, goal) do
    decls = Enum.map_join(tr.decls, "\n", fn {c, s} -> "(declare-const #{c} #{sort(s)})" end)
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

    """
    ; #{String.replace(goal.desc, "\n", " ")}
    (set-option :produce-models true)
    #{Translator.prelude()}
    #{decls}
    #{assumptions}
    #{path}
    #{query}\
    """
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

  defp parse_values(out) do
    ~r/\(\|p_([^|]+)\|\s+(\(-\s*\d+\)|-?\d+|true|false)\)/
    |> Regex.scan(out)
    |> Enum.map(fn [_, name, value] ->
      value = Regex.replace(~r/^\(-\s*(\d+)\)$/, value, "-\\1")
      {name, value}
    end)
  end

  defp sort(:int), do: "Int"
  defp sort(:bool), do: "Bool"
end
