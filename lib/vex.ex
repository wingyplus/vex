defmodule Vex do
  @moduledoc """
  Design-by-contract and SMT-based formal verification for a subset of Elixir.

  Inspired by V's `v verify`. Attach contracts to a function with the
  `requires/1`, `ensures/1` and `decreases/1` macros placed right before its
  first clause:

      defmodule MyMath do
        use Vex

        requires b != 0
        ensures result * b + rem(a, b) == a
        def safe_div(a, b) when is_integer(a) and is_integer(b), do: div(a, b)

        requires n >= 0
        ensures result >= 1
        def fact(0), do: 1
        def fact(n) when is_integer(n) and n > 0, do: n * fact(n - 1)
      end

  Contracts do two things:

    * **Runtime checks.** Outside `:prod`, every call checks the
      preconditions on entry and the postconditions on return, and raises
      `Vex.ContractError` when one is violated. You can set this explicitly
      with `config :vex, runtime_checks: true | false`; this is read at
      compile time.

    * **Static proof.** `mix vex.verify` (or `Vex.verify/2`) translates each
      function to SMT-LIB and asks Z3 to prove its contracts for *all* inputs.
      It also proves these properties automatically: no division by zero, some
      function/case/cond clause always matches, and direct recursion
      terminates.

  See the README for the supported subset.
  """

  @doc false
  defmacro __using__(_opts) do
    quote do
      import Vex, only: [requires: 1, ensures: 1, decreases: 1]
      Module.register_attribute(__MODULE__, :vex_pending, [])
      Module.register_attribute(__MODULE__, :vex_defs, [])
      Module.register_attribute(__MODULE__, :vex_contracts, [])
      Module.register_attribute(__MODULE__, :vex_sealed, [])
      Module.put_attribute(__MODULE__, :vex_pending, [])
      Module.put_attribute(__MODULE__, :vex_defs, [])
      Module.put_attribute(__MODULE__, :vex_contracts, %{})
      @on_definition Vex.Collector
      @before_compile Vex.Collector
    end
  end

  @doc "Declares a precondition for the next function definition."
  defmacro requires(expr), do: push(:requires, expr)

  @doc """
  Declares a postcondition for the next function definition. The return value
  is available as `result`.
  """
  defmacro ensures(expr), do: push(:ensures, expr)

  @doc """
  Declares the termination measure of a directly recursive function: an integer
  expression over the parameters. Every recursive call must strictly decrease
  it, and it must stay non-negative. Defaults to the first integer parameter,
  or `length(xs)` when the first such parameter is a list `xs`.
  """
  defmacro decreases(expr), do: push(:decreases, expr)

  defp push(kind, expr) do
    quote do
      Vex.Collector.__push__(__MODULE__, unquote(kind), unquote(Macro.escape(expr)))
    end
  end

  @doc """
  Verifies the contracts of one module or a list of modules. Returns a list of
  `Vex.Result` structs.

  ## Options

    * `:solver` - path to the `z3` executable. Defaults to `$Z3_EXE`, then `z3`
      on `PATH`.
    * `:timeout` - per-query solver timeout in milliseconds. Defaults to 10000.
    * `:emit_smt` - directory to write each SMT-LIB query into.
  """
  def verify(modules, opts \\ [])
  def verify(modules, opts) when is_list(modules), do: Enum.flat_map(modules, &verify(&1, opts))
  def verify(module, opts) when is_atom(module), do: Vex.Verifier.verify(module, opts)
end

defmodule Vex.ContractError do
  @moduledoc "Raised at runtime when a `requires` or `ensures` clause does not hold."
  defexception [:kind, :module, :function, :expr, :file, :line, :args, :result]

  @impl true
  def message(e) do
    {name, arity} = e.function
    where = if e.file, do: " (#{Path.relative_to_cwd(e.file)}:#{e.line})", else: ""

    base =
      "#{e.kind} violated in #{inspect(e.module)}.#{name}/#{arity}#{where}: #{e.expr}\n" <>
        "    arguments: #{inspect(e.args)}"

    case e.result do
      {:ok, value} -> base <> "\n    result: #{inspect(value)}"
      _ -> base
    end
  end
end
