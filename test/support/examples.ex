defmodule Vex.Examples do
  @moduledoc false
  # Sample contracts. Compiled only in the test environment; try
  # `MIX_ENV=test mix vex.verify Vex.Examples`.
  use Vex

  alias Vex.Examples.Box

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

  ensures length(result) == length(xs) + length(ys)
  @spec concat(xs :: [integer()], ys :: [integer()]) :: [integer()]
  def concat(xs, ys), do: xs ++ ys

  ensures length(result) == length(xs)
  @spec naive_reverse(xs :: [integer()]) :: [integer()]
  def naive_reverse([]), do: []
  def naive_reverse([h | t]), do: naive_reverse(t) ++ [h]

  # The default measure would be `x`, which never changes.
  decreases length(xs)
  ensures result == x in xs
  @spec member?(x :: integer(), xs :: [integer()]) :: boolean()
  def member?(_x, []), do: false
  def member?(x, [h | t]), do: h == x or member?(x, t)

  # `in` in guards, with a list and with a range.
  ensures result >= 1 and result <= 3
  @spec rank(x :: integer()) :: integer()
  def rank(x) when x in [1, 2, 3], do: x
  def rank(x) when x in 4..10, do: 3
  def rank(_), do: 1

  # Contracts about every element, with Enum.all?/2 and Enum.any?/2.
  ensures Enum.all?(result, fn x -> x >= 0 end)
  @spec abs_all(xs :: [integer()]) :: [integer()]
  def abs_all([]), do: []
  def abs_all([h | t]), do: [abs(h) | abs_all(t)]

  requires Enum.all?(xs, &(&1 > 0))
  ensures result >= length(xs)
  @spec sum_positive(xs :: [integer()]) :: integer()
  def sum_positive([]), do: 0
  def sum_positive([h | t]), do: h + sum_positive(t)

  # `limit` is captured by the anonymous functions.
  requires Enum.all?(xs, fn x -> x <= limit end)
  ensures Enum.all?(result, fn x -> x <= limit + 1 end)
  @spec bump_all(xs :: [integer()], limit :: integer()) :: [integer()]
  def bump_all([], _limit), do: []
  def bump_all([h | t], limit), do: [h + 1 | bump_all(t, limit)]

  requires Enum.any?(xs, fn x -> x == 0 end)
  @spec first_of_some(xs :: [integer()]) :: integer()
  def first_of_some(xs), do: hd(xs)

  # all? over ++ splits into both sides.
  requires Enum.all?(xs, &(&1 >= 0)) and Enum.all?(ys, &(&1 >= 0))
  ensures Enum.all?(result, &(&1 >= 0))
  @spec join_nonneg(xs :: [integer()], ys :: [integer()]) :: [integer()]
  def join_nonneg(xs, ys), do: xs ++ ys

  # -- ranges ------------------------------------------------------------------

  requires lo <= hi
  ensures result in lo..hi
  @spec clamp_in(x :: integer(), lo :: integer(), hi :: integer()) :: integer()
  def clamp_in(x, lo, hi), do: x |> max(lo) |> min(hi)

  requires x in 0..100//5
  ensures rem(result, 5) == 0
  @spec next_multiple_of_5(x :: integer()) :: integer()
  def next_multiple_of_5(x), do: x + 5

  # Recursion on a range terminates by Range.size/1 by default. The @spec
  # names the parameter `r` for the contracts.
  requires r.step == 1
  ensures result == Range.size(r)
  @spec count_range(r :: Range.t()) :: non_neg_integer()
  def count_range(first..last//1) do
    if first > last, do: 0, else: 1 + count_range((first + 1)..last//1)
  end

  # -- structs -----------------------------------------------------------------

  requires box.lo <= box.hi
  ensures result in box.lo..box.hi
  @spec clamp_box(x :: integer(), box :: Box.t()) :: integer()
  def clamp_box(x, %Box{lo: lo, hi: hi}), do: x |> max(lo) |> min(hi)

  ensures result.lo <= result.hi
  @spec box(a :: integer(), b :: integer()) :: Box.t()
  def box(a, b), do: %Box{lo: min(a, b), hi: max(a, b)}

  # Uses the contract of a function in another module.
  ensures result >= 0
  @spec far(p :: Vex.Examples.Point.t()) :: integer()
  def far(p), do: Vex.Examples.Point.manhattan(p) + 1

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

  # Atoms, tuples and unions: `{:ok, q}` or `:error`.
  requires a >= 0 and b >= 0

  ensures (case result do
             {:ok, q} -> q >= 0 and q <= a
             :error -> b == 0
           end)

  @spec checked_div(a :: integer(), b :: integer()) :: {:ok, integer()} | :error
  def checked_div(_a, 0), do: :error
  def checked_div(a, b), do: {:ok, div(a, b)}

  requires a >= 0 and b >= 0
  ensures result >= 0 and result <= a
  @spec div_or_zero(integer(), integer()) :: integer()
  def div_or_zero(a, b) do
    case checked_div(a, b) do
      {:ok, q} -> q
      :error -> 0
    end
  end

  # The @spec says which atoms come back, so the caller's `case` needs no
  # catch-all clause.
  ensures (result == :neg and n < 0) or (result == :zero and n == 0) or
            (result == :pos and n > 0)

  @spec sign(integer()) :: :neg | :zero | :pos
  def sign(n) when n < 0, do: :neg
  def sign(0), do: :zero
  def sign(_n), do: :pos

  ensures result >= 0
  @spec magnitude(integer()) :: integer()
  def magnitude(n) do
    case sign(n) do
      :neg -> -n
      :zero -> 0
      :pos -> n
    end
  end

  # `nil` or an integer.
  ensures if is_integer(result), do: result >= 0 and result < length(xs), else: true
  @spec index_of(xs :: [integer()], x :: integer()) :: non_neg_integer() | nil
  def index_of([], _x), do: nil
  def index_of([x | _], x), do: 0

  def index_of([_ | t], x) do
    case index_of(t, x) do
      nil -> nil
      i when is_integer(i) -> i + 1
    end
  end

  ensures elem(result, 0) == elem(p, 1) and elem(result, 1) == elem(p, 0)
  @spec swap(p :: {integer(), integer()}) :: {integer(), integer()}
  def swap({a, b}), do: {b, a}

  # `{:ok, v}` could match either tuple type; the @spec's tags rule out
  # `{:ok, atom}`, so `v` is an integer.
  ensures result >= 0
  @spec value_or_zero(r :: {:ok, non_neg_integer()} | {:error, atom()}) :: non_neg_integer()
  def value_or_zero({:ok, v}), do: v + 0
  def value_or_zero({:error, _reason}), do: 0

  # `pos_integer()` is checked of the result and assumed of the argument.
  @spec succ(n :: non_neg_integer()) :: pos_integer()
  def succ(n), do: n + 1

  # No @spec or guard: Elixir's type inference says `x` is an integer,
  # because div/2 needs one.
  requires x >= 0
  ensures result * 2 <= x
  def half(x), do: div(x, 2)

  # Inferred: `b` is a boolean (`not/1` needs one).
  ensures result != b
  def flip(b), do: not b

  # Maps with fixed keys work like structs.
  ensures result.lo <= result.hi
  @spec span(a :: integer(), b :: integer()) :: %{lo: integer(), hi: integer()}
  def span(a, b), do: %{lo: min(a, b), hi: max(a, b)}

  requires s.lo <= s.hi
  ensures result >= 0
  @spec width(s :: %{lo: integer(), hi: integer()}) :: integer()
  def width(%{lo: lo, hi: hi}), do: hi - lo

  # Dynamic maps: one counter per key.
  ensures Map.has_key?(result, k)
  ensures Map.get(result, k, 0) == Map.get(counts, k, 0) + 1
  @spec tally(counts :: %{atom() => integer()}, k :: atom()) :: %{atom() => integer()}
  def tally(counts, k), do: Map.put(counts, k, Map.get(counts, k, 0) + 1)

  requires Map.has_key?(prices, item) and qty >= 0
  ensures result == Map.fetch!(prices, item) * qty

  @spec cost(prices :: %{integer() => integer()}, item :: integer(), qty :: integer()) ::
          integer()
  def cost(prices, item, qty), do: Map.fetch!(prices, item) * qty

  ensures if Map.has_key?(m, k), do: result == Map.fetch!(m, k), else: result == d
  @spec lookup_or(m :: %{integer() => integer()}, k :: integer(), d :: integer()) :: integer()
  def lookup_or(m, k, d) do
    case m do
      %{^k => v} -> v
      _ -> d
    end
  end

  ensures not Map.has_key?(result, k)
  @spec forget(m :: %{integer() => integer()}, k :: integer()) :: %{integer() => integer()}
  def forget(m, k), do: Map.delete(m, k)

  # `m[k]` is the value or nil; `case` narrows it.
  ensures result == Map.get(m, k, 0)
  @spec count_of(m :: %{atom() => integer()}, k :: atom()) :: integer()
  def count_of(m, k) do
    case m[k] do
      nil -> 0
      n when is_integer(n) -> n
    end
  end

  requires Map.has_key?(m, :a)
  @spec get_a(m :: %{atom() => integer()}) :: integer()
  def get_a(m), do: m.a

  # Every key must exist in `%{m | k => v}`.
  requires Map.has_key?(m, k)
  ensures Map.fetch!(result, k) == v

  @spec set_existing(m :: %{integer() => integer()}, k :: integer(), v :: integer()) ::
          %{integer() => integer()}
  def set_existing(m, k, v), do: %{m | k => v}

  # A map with fixed keys where a dynamic one is expected.
  ensures Map.get(result, :a, 0) == 2
  @spec tally_one() :: %{atom() => integer()}
  def tally_one(), do: tally(%{a: 1}, :a)

  # Map.put/3 can add a key to a map with fixed keys.
  ensures result.c == 3 and result.a == m.a
  @spec add_c(m :: %{a: integer()}) :: %{a: integer(), c: integer()}
  def add_c(m), do: Map.put(m, :c, 3)

  # `%{}` inside a tuple, as a dynamic map.
  ensures (case result do
             {:ok, m} -> not Map.has_key?(m, 1)
           end)

  @spec fresh() :: {:ok, %{integer() => integer()}}
  def fresh(), do: {:ok, %{}}
end
