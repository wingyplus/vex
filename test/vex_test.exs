defmodule VexTest.Req do
  use Vex
  defstruct [:a]
  @type t :: %__MODULE__{a: integer()}
end

defmodule VexTest.Named do
  use Vex
  defstruct name: "", size: 0
  @type t :: %__MODULE__{name: String.t(), size: integer()}
end

defmodule VexTest.WithRange do
  use Vex
  defstruct r: 0..1
  @type t :: %__MODULE__{r: Range.t()}
end

defmodule VexTest.Ping do
  use Vex
  def ping(n) when is_integer(n), do: VexTest.Pong.pong(n)
end

defmodule VexTest.Pong do
  use Vex
  def pong(n) when is_integer(n), do: VexTest.Ping.ping(n)
end

defmodule VexTest.Untyped do
  defstruct a: 0
end

defmodule VexTest.Bad do
  use Vex

  # Wrong postcondition: fails for a < b.
  ensures result >= a
  def wrong_max(a, b) when is_integer(a) and is_integer(b), do: if(a > b, do: b, else: a)

  # Division by zero possible.
  def avg(sum, n) when is_integer(sum) and is_integer(n), do: div(sum, n)

  # Not every integer matches a clause.
  def only_positive(n) when is_integer(n) and n > 0, do: n

  # Never terminates.
  def spin(0), do: 0
  def spin(n) when is_integer(n), do: spin(n + 1)

  # Its own recursive call's postcondition must not prove its termination.
  ensures n < 0
  def loops(n) when is_integer(n), do: if(n < 0, do: 1, else: loops(n))

  # Calls safe/1 without establishing its precondition.
  requires x > 0
  def safe(x) when is_integer(x), do: x
  def caller(y) when is_integer(y), do: safe(y)

  requires n > 0 and n < 0
  def impossible(n) when is_integer(n), do: n

  # hd/1 of a possibly empty list.
  @spec head(xs :: [integer()]) :: integer()
  def head(xs), do: hd(xs)

  # Wrong length claim: the counterexample is a list.
  ensures result == length(xs)
  @spec bad_len(xs :: [integer()]) :: integer()
  def bad_len([]), do: 0
  def bad_len([_ | t]), do: bad_len(t)

  # [] matches no clause.
  @spec only_cons([integer()]) :: integer()
  def only_cons([h | _]), do: h

  # The list grows on every call.
  @spec grow([integer()]) :: integer()
  def grow([]), do: 0
  def grow(xs), do: grow([1 | xs])

  # Forgets ys.
  ensures length(result) == length(xs)
  @spec bad_concat(xs :: [integer()], ys :: [integer()]) :: [integer()]
  def bad_concat(xs, ys), do: xs ++ ys

  # x not in xs says nothing about whether xs is empty.
  requires x not in xs
  @spec bad_first(x :: integer(), xs :: [integer()]) :: integer()
  def bad_first(x, xs), do: hd(xs) + x

  # The step may be zero.
  @spec make_range(a :: integer(), b :: integer(), s :: integer()) :: Range.t()
  def make_range(a, b, s), do: a..b//s

  # An empty range has no first element in it.
  ensures result in r
  @spec range_first(r :: Range.t()) :: integer()
  def range_first(r), do: r.first

  # Claims x always grows, but dx may be <= 0.
  ensures result.x > p.x
  @spec bump_x(p :: Vex.Examples.Point.t(), dx :: integer()) :: Vex.Examples.Point.t()
  def bump_x(p, dx), do: %{p | x: p.x + dx}

  # abs/1 can return 0.
  ensures Enum.all?(result, &(&1 > 0))
  @spec abs_pos(xs :: [integer()]) :: [integer()]
  def abs_pos([]), do: []
  def abs_pos([h | t]), do: [abs(h) | abs_pos(t)]

  # Breaks the precondition of a function in another module.
  def div_by_zero(a) when is_integer(a), do: Vex.Examples.safe_div(a, 0)

  # `atom()` includes true and false.
  ensures result == 0
  @spec is_true(x :: atom()) :: integer()
  def is_true(x), do: if(x == true, do: 1, else: 0)

  # Nothing rules out `{:ok, :x}`, so `v + 1` may get an atom.
  @spec untagged(r :: {atom(), integer()} | {atom(), atom()}) :: integer()
  def untagged({:ok, v}), do: v + 1
  def untagged(_), do: 0

  # -1 is not a non_neg_integer().
  def neg_succ(n) when is_integer(n), do: Vex.Examples.succ(-1) + n

  # The key may be missing.
  @spec price(prices :: %{integer() => integer()}, item :: integer()) :: integer()
  def price(prices, item), do: Map.fetch!(prices, item)

  # A stored value can be 0.
  ensures result > 0
  @spec stored(m :: %{integer() => integer()}) :: integer()
  def stored(m), do: Map.get(m, 1, 1)

  # `m.a` can be 0.
  ensures result > 0
  @spec field_a(m :: %{a: integer(), b: boolean()}) :: integer()
  def field_a(m), do: m.a

  # `:of` is not in the @spec.
  @spec switch(integer()) :: :on | :off
  def switch(n), do: if(n > 0, do: :on, else: :of)

  @spec speed(mode :: :fast | :slow) :: integer()
  def speed(:fast), do: 2
  def speed(:slow), do: 1

  # `:medium` is not a mode.
  def medium(n) when is_integer(n), do: speed(:medium) + n

  # The value in `{:ok, v}` can be 0.
  ensures result > 0
  @spec unwrap(r :: {:ok, integer()} | :error) :: integer()
  def unwrap({:ok, v}), do: v
  def unwrap(:error), do: 1

  # Without a @spec, `res` may be any atom besides `:error`.
  def unwrap_any(res) when is_atom(res) or is_integer(res) do
    case res do
      :error -> 0
      n when is_integer(n) -> n
    end
  end

  # Elixir's div truncates towards zero: div(-7, 2) == -3, not -4.
  requires b > 0
  ensures result * b <= a
  def floor_div_claim(a, b) when is_integer(a) and is_integer(b), do: div(a, b)
end

defmodule VexTest.Good do
  use Vex

  # Termination via an explicit measure: hi - lo shrinks.
  requires lo <= hi
  decreases hi - lo
  ensures result == hi

  def count_up(lo, hi) when is_integer(lo) and is_integer(hi) do
    if lo == hi, do: lo, else: count_up(lo + 1, hi)
  end

  ensures result == (b and not a) or (a and not b)
  def xor(a, b) when is_boolean(a) and is_boolean(b), do: a != b

  requires n >= 0
  ensures result >= 0

  def pipeline(n) when is_integer(n) do
    m = n * 2
    m |> abs() |> max(0)
  end
end

defmodule VexTest.Lists do
  use Vex

  # Nested lists: length/1 on the inner list.
  requires rows != []
  ensures result == length(hd(rows))
  @spec first_width(rows :: [[integer()]]) :: non_neg_integer()
  def first_width(rows), do: length(hd(rows))

  # Boolean lists.
  ensures result == (xs != [])
  @spec any_true(xs :: [boolean()]) :: boolean()
  def any_true([]), do: false
  def any_true([_ | _]), do: true

  # tl/1, and the default termination measure on it.
  ensures result >= 0
  @spec count(xs :: [integer()]) :: integer()
  def count(xs), do: if(xs == [], do: 0, else: 1 + count(tl(xs)))

  # case with [] and fixed-length patterns.
  ensures result >= 0 and result <= 2
  @spec small(xs :: [integer()]) :: integer()
  def small(xs) do
    case xs do
      [] -> 0
      [_] -> 1
      [_, _] -> 2
      [_, _ | _] -> 2
    end
  end

  @spec total([integer()]) :: integer()
  def total([]), do: 0
  def total([h | t]), do: h + total(t)

  # Membership implies non-empty.
  requires x in xs
  @spec first_of(x :: integer(), xs :: [integer()]) :: integer()
  def first_of(x, xs), do: hd(xs) + x

  # A non-empty prefix makes the result non-empty.
  requires xs != []
  ensures result == hd(xs)
  @spec head_of_concat(xs :: [integer()], ys :: [integer()]) :: integer()
  def head_of_concat(xs, ys), do: hd(xs ++ ys)

  # ++ and in on nested lists.
  ensures [] in result
  @spec with_empty(rows :: [[integer()]]) :: [[integer()]]
  def with_empty(rows), do: rows ++ [[]]

  # A non-empty range contains its first element, whatever the step.
  requires Range.size(r) > 0
  ensures result in r
  @spec nonempty_first(r :: Range.t()) :: integer()
  def nonempty_first(r), do: r.first

  # Decreasing ranges, stepped ranges in guards, and range patterns.
  ensures result in [-1, 0, 1, 2]
  @spec classify(x :: integer()) :: integer()
  def classify(x) when x in 10..1, do: -1
  def classify(x) when x in 11..20//3, do: 2
  def classify(x) when is_integer(x), do: if(x in 21..30//3, do: 1, else: 0)

  ensures result == r.step
  @spec step_of(r :: Range.t()) :: integer()
  def step_of(_first.._last//step = r) when is_struct(r, Range), do: step

  # Passes list literals to another function.
  @spec twice(a :: integer()) :: integer()
  def twice(a), do: total([a, a]) + total([])

  # A @spec name must not shadow the clause variable the contract uses.
  requires n > 0
  @spec positive(count :: integer()) :: integer()
  def positive(n), do: n
end

defmodule VexTest.Skips do
  use Vex

  def untyped(x), do: x
  def stringy(n) when is_integer(n), do: Integer.to_string(n)
  def uses_skipped(n) when is_integer(n), do: untyped(n)
  def mixed(n) when is_integer(n), do: [n, true]

  def missing_field(n) when is_integer(n), do: %VexTest.Req{}
  def wrong_field(n) when is_integer(n), do: %VexTest.Req{a: n > 0}
  def no_field(n) when is_integer(n), do: %VexTest.Req{a: n}.b

  @spec named_size(s :: VexTest.Named.t()) :: integer()
  def named_size(s), do: s.size

  @spec range_field(s :: VexTest.WithRange.t()) :: integer()
  def range_field(s), do: s.r.first

  @spec untyped_a(s :: VexTest.Untyped.t()) :: integer()
  def untyped_a(s), do: s.a

  # A range is a map, but its fields are not modelled as one.
  @spec range_map(r :: Range.t()) :: integer()
  def range_map(r) do
    case r do
      %{first: _} -> 1
      _ -> 0
    end
  end

  def fake_struct(n) when is_integer(n), do: %{__struct__: VexTest.Req, a: n}

  @spec size_of(m :: %{integer() => integer()}) :: integer()
  def size_of(m), do: map_size(m)

  @spec divides_all(xs :: [integer()]) :: boolean()
  def divides_all(xs), do: Enum.all?(xs, fn x -> div(10, x) > 0 end)

  @spec two_args(xs :: [integer()]) :: boolean()
  def two_args(xs), do: Enum.all?(xs, fn {a, _} -> a > 0 end)

  # `i` is still `nil | integer` here.
  @spec plus_one(x :: integer() | nil) :: integer()
  def plus_one(x) do
    case x do
      nil -> 0
      i -> i + 1
    end
  end

  # The element type is unknown: bump([true]) would raise.
  def bump(xs) when is_list(xs) do
    case xs do
      [] -> 0
      [h | _] -> h + 1
    end
  end

  def ping(n) when is_integer(n), do: pong(n)
  def pong(n) when is_integer(n), do: ping(n)
end

defmodule VexTest do
  use ExUnit.Case, async: true

  @moduletag :z3

  defp result(results, name, arity),
    do: Enum.find(results, &(&1.name == name and &1.arity == arity))

  defp failed_goal(r), do: Enum.find(r.goals, &(&1.status == :failed))

  setup_all do
    {:ok, bad: Vex.verify(VexTest.Bad)}
  end

  describe "static verification" do
    test "proves the examples" do
      results = Vex.verify(Vex.Examples)
      assert Enum.all?(results, &(&1.status == :proved)), Vex.Report.format(results)
      assert Vex.Report.exit_code(results) == 0
    end

    test "proves list functions" do
      results = Vex.verify(VexTest.Lists)
      assert Enum.all?(results, &(&1.status == :proved)), Vex.Report.format(results)
      assert VexTest.Lists.small([1, 2, 3]) == 2
      assert VexTest.Lists.twice(3) == 6
      assert_raise Vex.ContractError, fn -> VexTest.Lists.positive(0) end
    end

    test "proves measures, booleans, pipes and bindings" do
      results = Vex.verify(VexTest.Good)
      assert Enum.all?(results, &(&1.status == :proved)), Vex.Report.format(results)
    end

    test "wrong postcondition yields a counterexample", %{bad: bad} do
      r = result(bad, :wrong_max, 2)
      assert r.status == :failed
      goal = failed_goal(r)
      assert goal.desc == "ensures result >= a"
      cex = Map.new(goal.counterexample, fn {k, v} -> {k, String.to_integer(v)} end)
      assert cex["a"] > cex["b"]
    end

    test "division by zero", %{bad: bad} do
      r = result(bad, :avg, 2)
      assert r.status == :failed
      assert failed_goal(r).desc =~ "no division by zero"
      assert {"n", "0"} in failed_goal(r).counterexample
    end

    test "clause coverage", %{bad: bad} do
      assert failed_goal(result(bad, :only_positive, 1)).desc =~ "FunctionClauseError"
    end

    test "termination", %{bad: bad} do
      assert failed_goal(result(bad, :spin, 1)).desc =~ "termination"
    end

    test "a self-call's postcondition cannot prove its own termination", %{bad: bad} do
      r = result(bad, :loops, 1)
      assert r.status == :failed
      assert failed_goal(r).desc =~ "termination"
    end

    test "report shows failures and counterexamples", %{bad: bad} do
      report = Vex.Report.format(bad)
      assert report =~ "VexTest.Bad.wrong_max/2 - FAILED"
      assert report =~ "counterexample: a = "
    end

    test "callee precondition at call site", %{bad: bad} do
      assert result(bad, :safe, 1).status == :proved
      assert failed_goal(result(bad, :caller, 1)).desc =~ "precondition of safe/1"
    end

    test "unsatisfiable precondition", %{bad: bad} do
      assert failed_goal(result(bad, :impossible, 1)).desc == "requires is satisfiable"
    end

    test "div truncates like the BEAM", %{bad: bad} do
      r = result(bad, :floor_div_claim, 2)
      assert r.status == :failed
      cex = Map.new(failed_goal(r).counterexample, fn {k, v} -> {k, String.to_integer(v)} end)
      assert div(cex["a"], cex["b"]) * cex["b"] > cex["a"]
    end

    test "hd/1 on an empty list", %{bad: bad} do
      goal = failed_goal(result(bad, :head, 1))
      assert goal.desc =~ "hd/1 gets a non-empty list"
      assert goal.counterexample == [{"xs", "[]"}]
    end

    test "list counterexamples are rendered as Elixir lists", %{bad: bad} do
      [{"xs", xs}] = failed_goal(result(bad, :bad_len, 1)).counterexample
      assert String.starts_with?(xs, "[")
      {list, []} = Code.eval_string(xs)
      assert is_list(list) and list != []
    end

    test "list clause coverage and termination", %{bad: bad} do
      assert failed_goal(result(bad, :only_cons, 1)).counterexample == [{"arg1", "[]"}]
      assert failed_goal(result(bad, :grow, 1)).desc =~ "termination: `length(xs)`"
    end

    test "++ and in", %{bad: bad} do
      [{"xs", xs}, {"ys", ys}] = failed_goal(result(bad, :bad_concat, 2)).counterexample
      assert ys != "[]", "xs = #{xs}"

      goal = failed_goal(result(bad, :bad_first, 2))
      assert goal.desc =~ "hd/1 gets a non-empty list"
      assert {"xs", "[]"} in goal.counterexample
    end

    test "ranges", %{bad: bad} do
      goal = failed_goal(result(bad, :make_range, 3))
      assert goal.desc =~ "range step is non-zero"
      assert {"s", "0"} in goal.counterexample

      [{"r", r}] = failed_goal(result(bad, :range_first, 1)).counterexample
      {range, []} = Code.eval_string(r)
      assert %Range{} = range
      assert Range.size(range) == 0
    end

    test "structs", %{bad: bad} do
      goal = failed_goal(result(bad, :bump_x, 2))
      assert goal.desc == "ensures result.x > p.x"
      cex = Map.new(goal.counterexample)
      {point, []} = Code.eval_string(cex["p"])
      assert %Vex.Examples.Point{} = point
      assert String.to_integer(cex["dx"]) <= 0

      results = Vex.verify([Vex.Examples.Point, VexTest.Req])
      assert Enum.all?(results, &(&1.status == :proved)), Vex.Report.format(results)
      refute Enum.any?(results, &(&1.name == :__struct__))
    end

    test "Enum.all? contracts", %{bad: bad} do
      [{"xs", xs}] = failed_goal(result(bad, :abs_pos, 1)).counterexample
      {list, []} = Code.eval_string(xs)
      assert 0 in list
    end

    test "atoms, tuples and unions", %{bad: bad} do
      assert [{"x", "true"}] = failed_goal(result(bad, :is_true, 1)).counterexample

      assert failed_goal(result(bad, :untagged, 1)).desc =~
               "`{:ok, v}` only matches values its code can handle"

      assert failed_goal(result(bad, :neg_succ, 1)).desc ==
               "argument `n` of Vex.Examples.succ/1 matches @spec `non_neg_integer()`"

      assert failed_goal(result(bad, :switch, 1)).desc ==
               "the result matches @spec `:on | :off`"

      assert failed_goal(result(bad, :medium, 1)).desc ==
               "argument `mode` of speed/1 matches @spec `:fast | :slow`"

      assert [{"r", "{:ok, 0}"}] = failed_goal(result(bad, :unwrap, 1)).counterexample

      r = result(bad, :unwrap_any, 1)
      assert failed_goal(r).desc =~ "a case clause matches"
      assert [{"res", ":other_atom_" <> _}] = failed_goal(r).counterexample
    end

    test "types inferred by Elixir fill in missing ones" do
      assert Vex.Inferred.param(Vex.Examples, :half, 1, 0) == quote(do: integer())
      assert Vex.Inferred.types(VexTest.Bad) == %{}, "modules compiled in memory have none"
    end

    test "maps", %{bad: bad} do
      r = result(bad, :price, 2)
      assert failed_goal(r).desc == "key exists in `Map.fetch!(prices, item)` (no KeyError)"
      assert [{"item", _}, {"prices", "%{}"}] = Enum.sort(failed_goal(r).counterexample)

      # The solver may pick a map with a value at every key.
      [{"m", m}] = failed_goal(result(bad, :stored, 1)).counterexample
      assert m =~ ~r/(1|\(any other key\)) => (0|-\d+)/

      [{"m", m}] = failed_goal(result(bad, :field_a, 1)).counterexample
      assert {%{a: a, b: b}, []} = Code.eval_string(m)
      assert a <= 0 and is_boolean(b)
    end

    test "calls to other modules", %{bad: bad} do
      r = result(bad, :div_by_zero, 1)
      assert failed_goal(r).desc == "precondition of Vex.Examples.safe_div/2: b != 0"
      # Vex.Examples was not verified in this run, so its contract is unproved.
      assert r.assumes == ["Vex.Examples.safe_div/2"]

      [ping, pong] = Vex.verify([VexTest.Ping, VexTest.Pong])
      assert ping.reason =~ "mutual recursion" and pong.reason =~ "mutual recursion"
    end

    test "exit code is 1 on failure", %{bad: bad} do
      assert Vex.Report.exit_code(bad) == 1
    end

    test "unsupported code is skipped with a reason" do
      results = Vex.verify(VexTest.Skips)
      assert Enum.all?(results, &(&1.status == :skipped))
      assert result(results, :untyped, 1).reason =~ "cannot infer the type of parameter `x`"
      assert result(results, :stringy, 1).reason =~ "remote call to Integer.to_string/1"
      assert result(results, :uses_skipped, 1).reason =~ "calls untyped/1"
      assert result(results, :ping, 1).reason =~ "mutual recursion"
      assert result(results, :mixed, 1).reason =~ "mixed-type list"

      assert result(results, :missing_field, 1).reason =~
               "field `a` of %VexTest.Req{} must be given"

      assert result(results, :wrong_field, 1).reason =~ "is boolean, expected integer"
      assert result(results, :no_field, 1).reason =~ "has no field `b`"
      assert result(results, :named_size, 1).reason =~ "field `name` of %VexTest.Named{}"
      assert result(results, :range_field, 1).reason =~ "is a range"

      assert result(results, :untyped_a, 1).reason =~
               "cannot read the field types of %VexTest.Untyped{}"

      assert result(results, :size_of, 1).reason =~ "needs a map with fixed keys"
      assert result(results, :range_map, 1).reason =~ "map pattern `%{first: _}` on a range"
      assert result(results, :fake_struct, 1).reason =~ "builds a struct by hand"

      assert result(results, :divides_all, 1).reason =~
               "partial operation in an anonymous function"

      assert result(results, :two_args, 1).reason =~ "needs `fn x -> ... end`"
      assert result(results, :bump, 1).reason =~ "cannot infer the element type of parameter `xs`"

      assert result(results, :plus_one, 1).reason =~
               "expected `i` to be integer, got atom | integer; narrow it first"

      assert Vex.Report.exit_code(results) == 3
    end
  end
end

defmodule VexRuntimeTest do
  use ExUnit.Case, async: true

  test "functions still work" do
    assert Vex.Examples.safe_div(7, 2) == 3
    assert Vex.Examples.fact(5) == 120
    assert Vex.Examples.clamp(15, 0, 10) == 10
    assert Vex.Examples.gcd(12, 18) == 6
    assert Vex.Examples.sum([1, 2, 3]) == 6
    assert Vex.Examples.reverse([1, 2, 3], []) == [3, 2, 1]
    assert Vex.Examples.naive_reverse([1, 2, 3]) == [3, 2, 1]
    assert Vex.Examples.member?(2, [1, 2]) and not Vex.Examples.member?(5, [1, 2])
    assert Enum.map([2, 7, 42], &Vex.Examples.rank/1) == [2, 3, 1]
    assert Vex.Examples.count_range(3..7//1) == 5
    assert Vex.Examples.clamp_in(50, 0, 10) == 10
    assert Vex.Examples.box(5, 2) == %Vex.Examples.Box{lo: 2, hi: 5}
    assert Vex.Examples.bump_all([1, 2], 2) == [2, 3]
    assert Vex.Examples.checked_div(7, 2) == {:ok, 3} and Vex.Examples.checked_div(7, 0) == :error
    assert Vex.Examples.magnitude(-4) == 4
    assert Vex.Examples.index_of([5, 6, 7], 7) == 2 and Vex.Examples.index_of([5], 7) == nil
    assert Vex.Examples.swap({1, 2}) == {2, 1}
    assert Vex.Examples.tally(%{a: 1}, :a) == %{a: 2} and Vex.Examples.tally(%{}, :b) == %{b: 1}
    assert Vex.Examples.width(Vex.Examples.span(5, 2)) == 3
    assert Vex.Examples.count_of(%{a: 4}, :a) == 4 and Vex.Examples.count_of(%{}, :a) == 0
    assert Vex.Examples.set_existing(%{1 => 2}, 1, 5) == %{1 => 5}
    assert Vex.Examples.add_c(%{a: 1}) == %{a: 1, c: 3}
    assert Vex.Examples.fresh() == {:ok, %{}}
    assert_raise Vex.ContractError, fn -> Vex.Examples.cost(%{}, 1, 2) end
    assert_raise Vex.ContractError, fn -> Vex.Examples.sum_positive([1, 0]) end
    assert Vex.Examples.Point.move_x(%Vex.Examples.Point{x: 1, y: 2}, 3).x == 4
    assert_raise Vex.ContractError, fn -> Vex.Examples.count_range(1..5//2) end
    assert_raise Vex.ContractError, fn -> Vex.Examples.first([]) end
  end

  test "precondition violations raise" do
    e = assert_raise Vex.ContractError, fn -> Vex.Examples.safe_div(1, 0) end
    assert e.kind == :requires
    assert e.expr == "b != 0"
    assert e.args == [1, 0]
    assert Exception.message(e) =~ "requires violated in Vex.Examples.safe_div/2"
  end

  test "postcondition violations raise" do
    e = assert_raise Vex.ContractError, fn -> VexTest.Bad.wrong_max(5, 1) end
    assert e.kind == :ensures
    assert e.result == {:ok, 1}
  end

  test "recursive calls are checked too" do
    assert VexTest.Good.count_up(1, 4) == 4
  end

  test "contracts must precede the first clause" do
    code = """
    defmodule VexTest.Misplaced do
      use Vex
      def f(0), do: 0
      requires n > 0
      def f(n), do: n
    end
    """

    assert_raise CompileError, ~r/must come before its first clause/, fn ->
      Code.compile_string(code)
    end
  end

  test "dangling contract" do
    code = """
    defmodule VexTest.Dangling do
      use Vex
      requires true
    end
    """

    assert_raise CompileError, ~r/must be followed by a function definition/, fn ->
      Code.compile_string(code)
    end
  end
end

defmodule VexRuntimeConfigTest do
  use ExUnit.Case, async: false

  test "runtime checks can be disabled at compile time" do
    Application.put_env(:vex, :runtime_checks, false)

    try do
      Code.compile_string("""
      defmodule VexTest.Unchecked do
        use Vex
        requires x > 0
        def id(x) when is_integer(x), do: x
      end
      """)

      assert apply(VexTest.Unchecked, :id, [-1]) == -1
    after
      Application.delete_env(:vex, :runtime_checks)
    end
  end
end
