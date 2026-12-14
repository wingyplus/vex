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

Contracts are checked at runtime outside `:prod`, and `mix vex.verify` proves
them for all inputs with [Z3](https://github.com/Z3Prover/z3), which must be on
`PATH` (or in `$Z3_EXE`).

## Documentation

The full documentation is in the module docs:

- [`Vex`](lib/vex.ex): contracts, what gets proved, supported types (integers,
  booleans, atoms, tuples, unions, lists, ranges, maps, structs), termination, and limits. In IEx: `h Vex`.
- [`Mix.Tasks.Vex.Verify`](lib/mix/tasks/vex.verify.ex): the
  `mix vex.verify` command, its options and exit codes. Run
  `mix help vex.verify`.

Try it on the bundled examples with `MIX_ENV=test mix vex.verify Vex.Examples`.
