defmodule Mix.Tasks.Vex.Verify do
  @shortdoc "Proves Vex contracts with an SMT solver (Z3)"
  @moduledoc """
  Proves the contracts of every module that uses `Vex`.

      mix vex.verify [MODULE ...] [options]

  Without module names, verifies every module in the current application that
  uses `Vex`.

  ## Options

    * `--solver PATH` - Z3 executable (default: `$Z3_EXE`, then `z3` on PATH)
    * `--timeout MS` - per-query solver timeout (default: 10000)
    * `--emit-smt DIR` - write every SMT-LIB query to DIR
    * `--allow-skips` - exit 0 even if some functions were skipped

  ## Exit codes

    * 0 - every function proved
    * 1 - a goal was disproved or inconclusive
    * 2 - solver not found or invalid input
    * 3 - some functions were skipped (without `--allow-skips`), or nothing was checked
  """
  use Mix.Task

  @switches [solver: :string, timeout: :integer, emit_smt: :string, allow_skips: :boolean]

  @impl true
  def run(argv) do
    {opts, args, invalid} = OptionParser.parse(argv, strict: @switches)

    if invalid != [] do
      Mix.shell().error("invalid options: #{inspect(invalid)}")
      exit({:shutdown, 2})
    end

    Mix.Task.run("compile")

    modules = if args == [], do: discover(), else: Enum.map(args, &Module.concat([&1]))

    if modules == [] do
      Mix.shell().info("No modules use Vex.")
      exit({:shutdown, 3})
    end

    results =
      try do
        Vex.verify(modules, opts)
      rescue
        e in [Vex.SolverError, ArgumentError] ->
          Mix.shell().error(Exception.message(e))
          exit({:shutdown, 2})
      end

    Mix.shell().info(Vex.Report.format(results))

    case Vex.Report.exit_code(results, opts) do
      0 -> :ok
      code -> exit({:shutdown, code})
    end
  end

  defp discover do
    Mix.Project.compile_path()
    |> Path.join("*.beam")
    |> Path.wildcard()
    |> Enum.map(&(&1 |> Path.basename(".beam") |> String.to_atom()))
    |> Enum.filter(&(Code.ensure_loaded?(&1) and function_exported?(&1, :__vex__, 0)))
    |> Enum.sort()
  end
end
