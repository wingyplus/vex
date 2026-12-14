defmodule Vex do
  @moduledoc ~S"""
  Design-by-contract and SMT-based formal verification for a subset of Elixir,
  inspired by [V's `v verify`](https://github.com/vlang/v/blob/master/doc/formal_verification.md).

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

  ```text
  $ mix vex.verify
  MyMath.safe_div/2 - proved (5 goals)
  MyMath.fact/1 - proved (5 goals)
  ```

  Contracts are checked in two ways:

    * **At runtime.** Outside `:prod`, each call checks `requires` on entry
      and `ensures` on return, and raises `Vex.ContractError` on a violation.
      Set `config :vex, runtime_checks: true | false` to choose explicitly;
      it is read at compile time.

    * **Statically**, with `mix vex.verify` (see `Mix.Tasks.Vex.Verify`) or
      `verify/2`: every function is translated to SMT-LIB, and Z3 proves the
      contracts for *all* inputs or returns a counterexample.

  ## Contracts

  Put these before a function's first clause:

  | Macro            | Meaning                                         |
  | ---------------- | ----------------------------------------------- |
  | `requires expr`  | Precondition, over parameter names              |
  | `ensures expr`   | Postcondition; `result` is the return value     |
  | `decreases expr` | Termination measure for direct recursion        |

  A contract refers to parameters by name. Each name comes from the first
  of these that names the position:

    1. a bodyless head, like `def f(a, b)`
    2. a clause that binds the position to a plain variable, so `def fact(0)`
       followed by `def fact(n)` names the parameter `n` (`[h | t] = xs` counts)
    3. a named `@spec` argument, like `@spec f(xs :: [integer()]) :: integer()`

  ## What gets proved

  Without any annotations:

    * no division by zero (`div/2`, `rem/2`)
    * some function clause matches (no `FunctionClauseError`), and likewise
      for `case` (`CaseClauseError`), `cond` (`CondClauseError`) and `=`
      (`MatchError`)
    * `hd/1` and `tl/1` get a non-empty list
    * a range step is non-zero
    * direct recursion terminates
    * callees' `requires` hold at every call site
    * what a `@spec` says beyond the plain type, for the result and for
      every argument passed to the function: the atoms it names
      (`:on | :off`), which union members (`{:ok, integer()} | :error`), and
      integer refinements (`non_neg_integer()`, `pos_integer()`,
      `neg_integer()`, `1..10`, literals). Element types inside lists are not
      refined.

  With contracts:

    * `ensures` holds on every return, assuming `requires`
    * `requires` is satisfiable

  Calls are **modular**: a caller relies only on the callee's contract, never
  on its body. A callee with no contract therefore tells the caller nothing
  about its result. This works across modules that use Vex. Modules verified
  in one run share their results; a callee module outside the run is only
  read for its contracts, and the report notes that the caller "assumes the
  unproved contracts" of those callees.

  ## Types

  The supported types are integers (unbounded, as on the BEAM), booleans,
  atoms (`nil` included), tuples, proper lists (nested too), ranges, maps
  (see below), structs whose fields have these types, and unions of them such as
  `{:ok, integer()} | :error` or `integer() | nil`. A parameter's type comes
  from its `@spec` (`integer()`, `non_neg_integer()`, `boolean()`, `atom()`,
  `:ok`, `{t1, t2}`, `t1 | t2`, `[t]`, `list(t)`, `Range.t()`, `Mod.t()`,
  `t()`, `%Mod{}`, ...), from `is_integer/1`, `is_boolean/1`, `is_atom/1`,
  `is_nil/1`, `is_list/1` or `is_struct(x, Mod)` guards, or from literal,
  tuple, list, range and struct patterns. When clauses use different types
  (`def f(nil)` and `def f(n) when is_integer(n)`), the parameter is their
  union. A list parameter needs a known element type, usually from `@spec`,
  or it is skipped.

  When none of these gives a type, Vex falls back on the type Elixir's own
  type checker inferred (stored in the module's `.beam` file):

      requires x >= 0
      ensures result * 2 <= x
      def half(x), do: div(x, 2)   # x is an integer: div/2 needs one

  Only the plain type is taken from inference, never which atoms or integers:
  inference describes what the code can handle, which is not a guarantee
  about its callers. It rarely knows list element types, and modules compiled
  in memory (from `.exs` files) have no `.beam` to read. The format is
  internal to Elixir; if it changes, Vex simply gets no inferred types.

  **The proof assumes inputs have these types.** It does not check them.

  ## Atoms, tuples and unions

      requires a >= 0 and b >= 0

      ensures (case result do
                 {:ok, q} -> q >= 0 and q <= a
                 :error -> b == 0
               end)

      @spec checked_div(a :: integer(), b :: integer()) :: {:ok, integer()} | :error
      def checked_div(_a, 0), do: :error
      def checked_div(a, b), do: {:ok, div(a, b)}

  A value whose type is a union must be narrowed before it is used as one
  member: by a pattern (`{:ok, q} ->`), or by a type test in a guard, `if`,
  `cond` or the left side of `and` (`i when is_integer(i) ->`). `x + 1` on an
  `integer() | nil` is skipped with a hint. `elem/2` (with a literal index),
  `tuple_size/1`, `==` across types (always false) and `if` without `else`
  (returns `nil`) work as in Elixir.

  A pattern such as `{:ok, v}` can fit several members of a union by type,
  like both tuples of `{:ok, integer()} | {:error, atom()}`. Vex then treats
  each member separately; one whose code doesn't fit (here `v + 1` on an
  atom) is dropped, with a goal that it can't be reached. The atoms in the
  `@spec` prove that goal.

  The atoms a `@spec` lists are part of the proof. With
  `@spec sign(integer()) :: :neg | :zero | :pos`, Vex proves `sign/1` returns
  only those atoms, and a caller's `case sign(n)` with three clauses needs no
  catch-all. Without such a type, an atom value may be any atom; a
  counterexample may then show a made-up one, like `:other_atom_3`.

  ## Lists

      ensures length(result) == length(xs)
      @spec double(xs :: [integer()]) :: [integer()]
      def double([]), do: []
      def double([h | t]), do: [2 * h | double(t)]

      requires xs != []
      @spec first(xs :: [integer()]) :: integer()
      def first(xs), do: hd(xs)

      ensures length(result) == length(xs) + length(ys)
      @spec concat(xs :: [integer()], ys :: [integer()]) :: [integer()]
      def concat(xs, ys), do: xs ++ ys

  Supported: `[]`, `[a, b]`, `[h | t]` as values and patterns, `length/1`,
  `hd/1`, `tl/1`, `++`, `x in list`, and `==`.

  `length/1`, `++` and `in` are recursive SMT functions. Z3 can't prove
  general facts about them by induction. For each term the translation
  creates, Vex therefore also asserts `length(l) >= 0`,
  `length(a ++ b) == length(a) + length(b)` and
  `x in a ++ b == (x in a or x in b)`. Other list properties that need
  induction, such as `x in reverse(xs)`, may come back `unknown`.

  A failed goal on a list gives the counterexample as an Elixir list, such
  as `xs = [3, 7]`.

  ### Every element: `Enum.all?/2` and `Enum.any?/2`

      ensures Enum.all?(result, fn x -> x >= 0 end)
      @spec abs_all(xs :: [integer()]) :: [integer()]
      def abs_all([]), do: []
      def abs_all([h | t]), do: [abs(h) | abs_all(t)]

      requires Enum.all?(xs, fn x -> x <= limit end)
      ensures Enum.all?(result, &(&1 <= limit + 1))
      @spec bump_all(xs :: [integer()], limit :: integer()) :: [integer()]
      def bump_all([], _limit), do: []
      def bump_all([h | t], limit), do: [h + 1 | bump_all(t, limit)]

  The function must be `fn x -> ... end` or `&(...&1...)` with one plain
  argument. It may use variables from outside (like `limit`), and its body may
  only use operations that cannot raise and no calls. Each such function
  becomes a recursive SMT predicate; the same function written twice is one
  predicate. Vex also asserts `all?(a ++ b) == (all?(a) and all?(b))` (and the
  same with `or` for `any?`). `Enum.member?/2` and `Enum.count/1` mean `in`
  and `length/1`.

  ## Ranges

      requires lo <= hi
      ensures result in lo..hi
      @spec clamp(x :: integer(), lo :: integer(), hi :: integer()) :: integer()
      def clamp(x, lo, hi), do: x |> max(lo) |> min(hi)

      requires r.step == 1
      ensures result == Range.size(r)
      @spec count(r :: Range.t()) :: non_neg_integer()
      def count(first..last//1) do
        if first > last, do: 0, else: 1 + count((first + 1)..last//1)
      end

  Supported: `a..b` (counting down when `a > b`), `a..b//step`,
  `first..last//step` patterns, `r.first`, `r.last`, `r.step`,
  `Range.size/1`, `x in range` (which respects the step, also in guards), and
  `==`. Lists of ranges are not supported.

  ## Structs

      defmodule Point do
        use Vex

        defstruct x: 0, y: 0
        @type t :: %__MODULE__{x: integer(), y: integer()}

        ensures result.x == p.x + dx and result.y == p.y
        @spec move_x(p :: t(), dx :: integer()) :: t()
        def move_x(p, dx), do: %{p | x: p.x + dx}

        ensures result >= 0
        @spec manhattan(p :: t()) :: non_neg_integer()
        def manhattan(%__MODULE__{x: x, y: y}), do: abs(x) + abs(y)
      end

  Supported: `%Mod{k: v}` (omitted fields take their defaults),
  `%Mod{s | k: v}` and `%{s | k: v}`, `s.field`, `%Mod{k: p}` and `%{k: p}`
  patterns, `==`, and `is_struct/1,2`. Aliases and `__MODULE__` work.

  Field types come from the struct's `@type t :: %__MODULE__{...}`. When the
  struct module uses Vex, the type is recorded at compile time; otherwise it
  is read from the module's `.beam` file, so a struct defined in an `.exs`
  file must `use Vex`. A function is skipped when:

    * the struct has no `@type t`, or a field type is outside the subset
      (such as `String.t()`) or is a range
    * the struct refers to itself, directly or through another struct
    * a construction omits a field whose default (often `nil`) is outside the
      subset, or gives a field a value of the wrong type

  As with parameters, **field types are assumed, not checked**: a struct
  built elsewhere with a wrong field type is outside what the proof covers.
  Counterexamples print as structs, like `p = %Point{x: 0, y: 0}`.

  ## Maps

  A map with literal atom keys, like `%{lo: 1, hi: 2}` or
  `%{lo: integer(), hi: integer()}` in a `@spec`, has a fixed set of keys and
  works like a struct: `m.lo`, `%{m | lo: 0}`, patterns like `%{lo: lo}`,
  `Map.put/3` and `Map.delete/2` (which change the set of keys), and
  `map_size/1`.

      ensures result.lo <= result.hi
      @spec span(a :: integer(), b :: integer()) :: %{lo: integer(), hi: integer()}
      def span(a, b), do: %{lo: min(a, b), hi: max(a, b)}

  A map typed `%{k => v}` (or `%{optional(k) => v}`), or a literal with
  non-atom keys, is dynamic: any keys of type `k`. It supports `Map.get/2,3`,
  `m[k]` (which may return `nil`), `Map.fetch!/2` and `m.key` (each with a
  goal that the key exists), `Map.has_key?/2`, `Map.put/3`, `Map.delete/2`,
  `%{m | k => v}`, and patterns like `%{^k => v}`. A map with fixed keys is
  accepted where a dynamic one is expected.

      ensures Map.get(result, k, 0) == Map.get(counts, k, 0) + 1
      @spec tally(counts :: %{atom() => integer()}, k :: atom()) :: %{atom() => integer()}
      def tally(counts, k), do: Map.put(counts, k, Map.get(counts, k, 0) + 1)

  Vex treats a dynamic map as a function from every key to "missing" or a
  value. Such maps need not be finite, so `map_size/1` is not supported on
  them, and a counterexample may show a value at every key, as
  `%{1 => 5, (any other key) => 0}`. Other `Map` functions and `Enum` over
  maps are not supported yet.

  ## Termination with `decreases`

  Each directly recursive call must make the measure smaller while keeping it
  `>= 0`. By default the measure is the first parameter that is an integer
  `n`, a list `xs` or a range `r`: `n`, `length(xs)` or `Range.size(r)`. That
  doesn't work for `gcd`, because `gcd(4, 6)` calls `gcd(6, 4)`:

      requires a >= 0 and b >= 0
      decreases b
      ensures result >= 0
      def gcd(a, 0) when is_integer(a), do: a
      def gcd(a, b) when is_integer(a) and is_integer(b), do: gcd(b, rem(a, b))

  Without `decreases b`, the proof fails:

  ```text
  FAILED: termination: `a` decreases and stays non-negative (lib/my_math.ex:4)
    counterexample: a = 0, b = 1
  ```

  The measure can be any integer expression over the parameters, such as
  `decreases hi - lo` or `decreases length(xs)`.

  ## Supported code

    * Expressions: `+ - *`, `div`, `rem` (truncating, BEAM semantics), `abs`,
      `max`, `min`, comparisons, `and/or/not/&&/||/!`, and the type tests
      above.
    * Control: multi-clause functions with guards, `if`/`unless`, `cond`,
      `case` (literal, variable, pin, tuple, list, range and struct patterns,
      guards), `x = expr` bindings, `|>`.
    * Calls: to verifiable functions in the same module, to public
      functions of other modules that use Vex (`Other.f(x)`, through aliases
      too), and direct recursion.

  Everything else is **skipped**, with the reason reported. That includes
  calls to modules that don't use Vex (such as most of `Enum`; the
  exceptions are `Enum.all?/2`, `Enum.any?/2`, `Enum.member?/2`,
  `Enum.count/1` and `Range.size/1`), floats,
  improper or mixed-type lists, strings, anonymous
  functions, mutual recursion (also across modules), `try`/`rescue`, processes, and calls to skipped
  functions. Skipped does not mean failed, but by default `mix vex.verify`
  exits with 3 when anything is skipped.

  ## How it works

    1. `use Vex` installs an `@on_definition` hook that records each clause's
       AST (before expansion) and the pending contract, plus a
       `@before_compile` hook that emits `__vex__/0` metadata and, if enabled,
       runtime wrappers built with `defoverridable` and `super`.
    2. `Vex.Translator` turns the clauses into an `ite` chain over SMT terms.
       Each partial operation becomes a goal guarded by its path condition.
       Each call gets a fresh result constant, constrained by the callee's
       `ensures`.
    3. `Vex.Solver` writes one SMT-LIB query per goal (`assert (not goal)`) and
       runs Z3. `unsat` means proved; `sat` means failed, with a
       counterexample.

  ## Trust and limits

    * Z3's answers are trusted; no proof certificates are produced.
    * Parameter and struct field types are assumptions, not checks. That
      includes the atoms a `@spec` names: they are checked at calls from
      verified code, not at runtime.
    * Only direct recursion gets a termination proof.
    * Runtime checks do not need the solver and are left out of `:prod`
      builds.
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
  def verify(modules, opts) when is_list(modules), do: Vex.Verifier.verify(modules, opts)
  def verify(module, opts) when is_atom(module), do: verify([module], opts)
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
