defmodule Vex.Report do
  @moduledoc "Formats verification results for humans and computes exit codes."

  alias Vex.Result

  def format(results) do
    body = Enum.map_join(results, "\n", &format_result/1)

    counts = Enum.frequencies_by(results, & &1.status)

    summary =
      [proved: "proved", failed: "failed", unknown: "unknown", skipped: "skipped"]
      |> Enum.map_join(", ", fn {k, label} -> "#{Map.get(counts, k, 0)} #{label}" end)

    body <> "\n\n" <> "#{length(results)} functions: " <> summary
  end

  defp format_result(%Result{} = r) do
    head = "#{inspect(r.module)}.#{r.name}/#{r.arity}"

    case r.status do
      :skipped ->
        "#{head} - skipped: #{r.reason} (#{loc(r, r.line)})"

      status ->
        n = length(r.goals)
        line = "#{head} - #{label(status)} (#{n} #{if n == 1, do: "goal", else: "goals"})"

        assumes =
          if r.assumes == [],
            do: [],
            else: ["  note: assumes the unproved contracts of #{Enum.join(r.assumes, ", ")}"]

        failures =
          for g <- r.goals, g.status != :proved do
            ["  #{label(g.status)}: #{g.desc} (#{loc(r, g.line)})"] ++
              cex(g) ++ if(g.message, do: ["    solver: #{g.message}"], else: [])
          end

        Enum.join([line | assumes ++ List.flatten(failures)], "\n")
    end
  end

  defp cex(%{counterexample: [_ | _] = values}),
    do: ["    counterexample: " <> Enum.map_join(values, ", ", fn {k, v} -> "#{k} = #{v}" end)]

  defp cex(_), do: []

  defp label(:proved), do: "proved"
  defp label(:failed), do: "FAILED"
  defp label(:unknown), do: "unknown"
  defp label(:error), do: "solver error"

  defp loc(r, line), do: "#{Path.relative_to_cwd(r.file || "nofile")}:#{line}"

  @doc """
  Exit code in the style of `v verify`: 0 everything proved, 1 something
  failed or was inconclusive, 3 incomplete coverage (skips) unless
  `allow_skips: true`, or nothing was checked at all.
  """
  def exit_code(results, opts \\ []) do
    statuses = Enum.map(results, & &1.status)
    checked = Enum.count(statuses, &(&1 != :skipped))

    cond do
      Enum.any?(statuses, &(&1 in [:failed, :unknown])) -> 1
      checked == 0 -> 3
      :skipped in statuses and not Keyword.get(opts, :allow_skips, false) -> 3
      true -> 0
    end
  end
end
