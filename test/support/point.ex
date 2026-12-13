defmodule Vex.Examples.Point do
  @moduledoc false
  # A struct whose module uses Vex: its field types are recorded at compile
  # time from `@type t`.
  use Vex

  defstruct x: 0, y: 0
  @type t :: %__MODULE__{x: integer(), y: integer()}

  ensures result.x == p.x + dx and result.y == p.y
  @spec move_x(p :: t(), dx :: integer()) :: t()
  def move_x(p, dx), do: %{p | x: p.x + dx}

  ensures result >= 0
  @spec manhattan(p :: t()) :: non_neg_integer()
  def manhattan(%__MODULE__{x: x, y: y}), do: abs(x) + abs(y)

  # Omitted fields take their defaults.
  ensures result == %__MODULE__{x: 0, y: 0}
  @spec origin() :: t()
  def origin, do: %__MODULE__{}

  ensures result >= 0
  @spec total(ps :: [t()]) :: integer()
  def total([]), do: 0
  def total([p | rest]), do: manhattan(p) + total(rest)
end

defmodule Vex.Examples.Box do
  @moduledoc false
  # A struct whose module does not use Vex: its field types are read from
  # the compiled .beam file.
  defstruct lo: 0, hi: 0
  @type t :: %__MODULE__{lo: integer(), hi: integer()}
end
