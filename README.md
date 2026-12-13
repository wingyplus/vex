# Vex

Design-by-contract and SMT-based formal verification for a subset of Elixir,
inspired by [V's `v verify`](https://github.com/vlang/v/blob/master/doc/formal_verification.md).

```elixir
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
```

```
$ mix vex.verify
MyMath.safe_div/2 - proved (5 goals)
MyMath.fact/1 - proved (5 goals)
```

Contracts are checked in two ways:

- **At runtime** (every env except `:prod`, or `config :vex, runtime_checks: bool`):
  each call checks `requires` on entry and `ensures` on return, and raises
  `Vex.ContractError` on a violation.
- **Statically** with `mix vex.verify`: every function is translated to SMT-LIB,
  and Z3 proves the contracts for *all* inputs or returns a counterexample.

## Contracts

Put these before a function's first clause:

| Macro            | Meaning                                                                                    |
| ---------------- | ------------------------------------------------------------------------------------------ |
| `requires expr`  | Precondition, over parameter names                                                         |
| `ensures expr`   | Postcondition; `result` is the return value                                                |
| `decreases expr` | Termination measure for direct recursion (defaults to the first integer or list parameter) |

### Lists

```elixir
ensures length(result) == length(xs)
@spec double(xs :: [integer()]) :: [integer()]
def double([]), do: []
def double([h | t]), do: [2 * h | double(t)]

requires xs != []
@spec first(xs :: [integer()]) :: integer()
def first(xs), do: hd(xs)
```

`++` and `in` work in code and contracts:

```elixir
ensures length(result) == length(xs) + length(ys)
@spec concat(xs :: [integer()], ys :: [integer()]) :: [integer()]
def concat(xs, ys), do: xs ++ ys

decreases length(xs)
ensures result == (x in xs)
@spec member?(x :: integer(), xs :: [integer()]) :: boolean()
def member?(_x, []), do: false
def member?(x, [h | t]), do: h == x or member?(x, t)
```

`length/1`, `++` and `in` are recursive SMT functions. Z3 can't prove
general facts about them by induction. For each term the translation creates,
Vex therefore also asserts `length(l) >= 0`,
`length(a ++ b) == length(a) + length(b)` and
`x in a ++ b == (x in a or x in b)`. Other list properties that need induction,
such as `x in reverse(xs)`, may come back `unknown`.

Named `@spec` arguments (`xs :: [integer()]`) give contracts a parameter
name when every clause uses a pattern. A failed goal on a list gives the
counterexample as an Elixir list, e.g. `xs = [3, 7]`.

### Termination with `decreases`

Each directly recursive call must make the measure smaller while keeping it
`>= 0`. By default the measure is the first integer parameter, or
`length(xs)` if the first such parameter is a list `xs`. The default doesn't
work for `gcd`, because `gcd(4, 6)` calls `gcd(6, 4)`:

```elixir
requires a >= 0 and b >= 0
decreases b
ensures result >= 0
def gcd(a, 0) when is_integer(a), do: a
def gcd(a, b) when is_integer(a) and is_integer(b), do: gcd(b, rem(a, b))
```

Without `decreases b`, the proof fails:

```
FAILED: termination: `a` decreases and stays non-negative (lib/my_math.ex:4)
  counterexample: a = 0, b = 1
```

The measure can be any integer expression over the parameters, e.g.
`decreases hi - lo` for a function that counts from `lo` up to `hi`.

Parameter names come from the first clause that binds each position to a plain
variable, so `def fact(0)` followed by `def fact(n)` names the parameter `n`. A
bodyless head like `def f(a, b)` can also name them.

## What gets proved

Without any annotations:

- no division by zero (`div/2`, `rem/2`)
- some function clause matches (no `FunctionClauseError`), and likewise for `case`
  (`CaseClauseError`), `cond` (`CondClauseError`) and `=` (`MatchError`)
- direct recursion terminates: the measure is `>= 0` and strictly decreases on each self-call
- callees' `requires` hold at every call site

With contracts:

- `ensures` holds on every return, assuming `requires`
- `requires` is satisfiable

Calls are **modular**: a caller relies only on the callee's contract, never on
its body. A callee with no contract therefore tells the caller nothing about
its result.

## Supported subset (MVP)

- Types: integers (unbounded, exactly as on the BEAM), booleans, and proper
  lists of these (nested lists too). A parameter's type comes from a
  `@spec`, from `is_integer/1` / `is_boolean/1` / `is_list/1` guards, or from
  literal and list patterns. A list parameter needs a known element type,
  usually from `@spec`, or it is skipped. **The proof assumes inputs
  have these types.**
- Expressions: `+ - *`, `div`, `rem` (truncating, BEAM semantics), `abs`, `max`, `min`,
  comparisons, `and/or/not/&&/||/!`, `is_integer/is_boolean/is_number/is_list`.
- Lists: `[]`, `[a, b]`, `[h | t]`, `length/1`, `hd/1`, `tl/1` (both must get
  a non-empty list), `++`, `x in list`, `x in lo..hi` (in bodies, contracts
  and guards), and `==` between lists.
- Control: multi-clause functions with guards, `if`/`unless` (with `else`),
  `cond`, `case` (literal, variable, pin and list patterns, guards),
  `x = expr` bindings, `|>`.
- Calls: local calls to other verifiable functions in the same module, and
  direct recursion.

Everything else is **skipped**, with the reason reported. That includes remote
calls (including `Enum`), floats, maps/tuples/structs, stepped ranges,
improper or mixed-type lists, anonymous functions, mutual
recursion, `try`/`rescue`, processes, and calls to skipped functions. Skipped
does not mean failed, but by default `mix vex.verify` exits with 3 when
anything is skipped.

## CLI

```
mix vex.verify [MODULE ...] [--solver PATH] [--timeout MS] [--emit-smt DIR] [--allow-skips]
```

Exit codes: `0` everything proved, `1` a goal failed or was inconclusive,
`2` solver missing or bad input, `3` skips (without `--allow-skips`) or nothing checked.

This needs [Z3](https://github.com/Z3Prover/z3) on `PATH` (or in `$Z3_EXE`). Try it on the
bundled examples with `MIX_ENV=test mix vex.verify Vex.Examples`.

## How it works

1. `use Vex` installs an `@on_definition` hook that records each clause's AST
   (before expansion) and the pending contract, plus a `@before_compile` hook
   that emits `__vex__/0` metadata and, if enabled, runtime wrappers built with
   `defoverridable` and `super`.
2. `Vex.Translator` turns clauses into an `ite` chain over SMT `Int`/`Bool`.
   Each partial operation becomes a goal guarded by its path condition. Each
   call gets a fresh result constant, constrained by the callee's `ensures`.
3. `Vex.Solver` writes one SMT-LIB query per goal (`assert (not goal)`) and
   runs Z3. `unsat` means proved; `sat` means failed, with a counterexample.

## Trust and limits

- Z3's answers are trusted; no proof certificates are produced.
- Parameter types are assumptions, not checks.
- Only direct recursion gets a termination proof.
- Runtime checks do not need the solver and are left out of `:prod` builds.
