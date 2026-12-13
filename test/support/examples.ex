defmodule Vex.Examples do
  @moduledoc false
  # Sample contracts. Compiled only in the test environment; try
  # `MIX_ENV=test mix vex.verify Vex.Examples`.
  use Vex

  requires b != 0
  ensures result * b + rem(a, b) == a
  def safe_div(a, b) when is_integer(a) and is_integer(b), do: div(a, b)

  ensures result >= a and result >= b
  ensures result == a or result == b
  def maximum(a, b) when is_integer(a) and is_integer(b), do: if(a >= b, do: a, else: b)

  requires lo <= hi
  ensures lo <= result and result <= hi

  def clamp(x, lo, hi) when is_integer(x) and is_integer(lo) and is_integer(hi) do
    cond do
      x < lo -> lo
      x > hi -> hi
      true -> x
    end
  end

  requires n >= 0
  ensures result >= 1
  def fact(0), do: 1
  def fact(n) when is_integer(n) and n > 0, do: n * fact(n - 1)

  requires n >= 0
  ensures 2 * result == n * (n + 1)
  def triangle(n) when is_integer(n), do: if(n == 0, do: 0, else: n + triangle(n - 1))

  # The default measure (the first integer parameter, `a`) does not shrink:
  # gcd(4, 6) calls gcd(6, 4). `b` does, because 0 <= rem(a, b) < b.
  requires a >= 0 and b >= 0
  decreases b
  ensures result >= 0
  def gcd(a, 0) when is_integer(a), do: a
  def gcd(a, b) when is_integer(a) and is_integer(b), do: gcd(b, rem(a, b))

  # -- lists -------------------------------------------------------------------
  # Element types come from @spec; named @spec arguments name the parameters.
  # Recursion on a list terminates by `length/1` of the first list parameter.

  @spec sum([integer()]) :: integer()
  def sum([]), do: 0
  def sum([h | t]), do: h + sum(t)

  requires xs != []
  @spec first(xs :: [integer()]) :: integer()
  def first(xs), do: hd(xs)

  ensures length(result) == length(xs)
  @spec double(xs :: [integer()]) :: [integer()]
  def double([]), do: []
  def double([h | t]), do: [2 * h | double(t)]

  ensures result >= 0 and result <= length(xs)
  @spec count_positive(xs :: [integer()]) :: non_neg_integer()
  def count_positive([]), do: 0
  def count_positive([h | t]), do: if(h > 0, do: 1, else: 0) + count_positive(t)

  ensures length(result) == length(xs) + length(acc)
  @spec reverse(xs :: [integer()], acc :: [integer()]) :: [integer()]
  def reverse([], acc), do: acc
  def reverse([h | t], acc), do: reverse(t, [h | acc])

  # Uses `fact/1`'s contract without looking at its body.
  requires n >= 0
  ensures result >= 2
  def fact_plus_one(n) when is_integer(n), do: fact(n) + 1

  ensures result >= 0

  def sign_square(x) when is_integer(x) do
    case x >= 0 do
      true -> x * x
      false -> -x * -x
    end
  end
end
