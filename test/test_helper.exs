exclude = if System.get_env("Z3_EXE") || System.find_executable("z3"), do: [], else: [:z3]
ExUnit.start(exclude: exclude)
