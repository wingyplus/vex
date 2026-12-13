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

defmodule VexTest.Skips do
  use Vex

  def untyped(x), do: x
  def stringy(n) when is_integer(n), do: Integer.to_string(n)
  def uses_skipped(n) when is_integer(n), do: untyped(n)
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

    test "exit code is 1 on failure", %{bad: bad} do
      assert Vex.Report.exit_code(bad) == 1
    end

    test "unsupported code is skipped with a reason" do
      results = Vex.verify(VexTest.Skips)
      assert Enum.all?(results, &(&1.status == :skipped))
      assert result(results, :untyped, 1).reason =~ "cannot infer the type of parameter `x`"
      assert result(results, :stringy, 1).reason =~ "remote calls"
      assert result(results, :uses_skipped, 1).reason =~ "calls untyped/1"
      assert result(results, :ping, 1).reason =~ "mutual recursion"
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
