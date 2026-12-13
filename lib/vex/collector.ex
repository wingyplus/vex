defmodule Vex.Collector do
  @moduledoc false
  # Captures function clauses and contracts at compile time, generates the
  # runtime contract wrappers and the `__vex__/0` metadata function.

  @doc false
  def __push__(mod, kind, ast) do
    Module.put_attribute(mod, :vex_pending, [
      {kind, ast} | Module.get_attribute(mod, :vex_pending)
    ])
  end

  @doc false
  def __on_definition__(env, kind, name, args, guards, body) do
    mod = env.module

    cond do
      Module.get_attribute(mod, :vex_sealed) ->
        :ok

      name == :__struct__ ->
        :ok

      kind not in [:def, :defp] ->
        if Module.get_attribute(mod, :vex_pending) != [] do
          compile_error!(env, "requires/ensures/decreases must be followed by a def or defp")
        end

      true ->
        key = {name, length(args)}
        defs = Module.get_attribute(mod, :vex_defs)
        pending = Enum.reverse(Module.get_attribute(mod, :vex_pending))

        if pending != [] do
          if Enum.any?(defs, &(&1.key == key)) do
            compile_error!(
              env,
              "contracts for #{name}/#{length(args)} must come before its first clause"
            )
          end

          decreases =
            case for({:decreases, e} <- pending, do: e) do
              [] -> nil
              [d] -> d
              _ -> compile_error!(env, "only one decreases clause is allowed per function")
            end

          contract = %{
            requires: for({:requires, e} <- pending, do: expand_aliases(e, env)),
            ensures: for({:ensures, e} <- pending, do: expand_aliases(e, env)),
            decreases: decreases && expand_aliases(decreases, env)
          }

          contracts = Module.get_attribute(mod, :vex_contracts)
          Module.put_attribute(mod, :vex_contracts, Map.put(contracts, key, contract))
          Module.put_attribute(mod, :vex_pending, [])
        end

        entry = %{
          key: key,
          kind: kind,
          args: expand_aliases(args, env),
          guards: expand_aliases(guards, env),
          body: body |> normalize_body() |> expand_aliases(env),
          head?: body == nil,
          line: env.line
        }

        Module.put_attribute(mod, :vex_defs, [entry | defs])
    end
  end

  # Resolves `Alias` and `__MODULE__` to module atoms, using the aliases in
  # scope. Only these nodes are touched, so macros like `if` stay unexpanded.
  defp expand_aliases(ast, env) do
    Macro.prewalk(ast, fn
      {:__aliases__, _, _} = a -> Macro.expand(a, env)
      {:__MODULE__, _, ctx} when is_atom(ctx) -> env.module
      other -> other
    end)
  end

  # In a @spec or @type, also resolve the local `t()` to `Module.t()`.
  defp expand_type(ast, env) do
    ast
    |> expand_aliases(env)
    |> Macro.prewalk(fn
      {:t, meta, []} -> {{:., meta, [env.module, :t]}, meta, []}
      other -> other
    end)
  end

  defp normalize_body(nil), do: nil

  defp normalize_body(body) when is_list(body) do
    case Keyword.keys(body) do
      [:do] -> Keyword.fetch!(body, :do)
      keys -> {:__vex_unsupported_body__, keys}
    end
  end

  @doc false
  defmacro __before_compile__(env) do
    mod = env.module

    if Module.get_attribute(mod, :vex_pending) != [] do
      compile_error!(env, "requires/ensures/decreases must be followed by a function definition")
    end

    defs = Enum.reverse(Module.get_attribute(mod, :vex_defs))
    contracts = Module.get_attribute(mod, :vex_contracts)
    types = typespecs(env)

    specs =
      defs
      |> Enum.map(& &1.key)
      |> Enum.uniq()
      |> Enum.map(fn key ->
        entries = Enum.filter(defs, &(&1.key == key))
        build_spec(env, key, entries, Map.get(contracts, key), Map.get(types, key))
      end)

    wrappers =
      if runtime_checks?(),
        do: for(spec <- specs, spec.contract?, do: wrapper(spec)),
        else: []

    quote do
      Module.put_attribute(__MODULE__, :vex_sealed, true)
      unquote_splicing(wrappers)
      @doc false
      def __vex__, do: unquote(Macro.escape(specs))

      @doc false
      def __vex_types__, do: unquote(Macro.escape(own_types(env)))
    end
  end

  # `@spec name(args) :: result` with exactly one spec per function.
  defp typespecs(env) do
    for {:spec, spec, _} <- Module.get_attribute(env.module, :spec) || [],
        {:"::", _, [{name, _, args}, result]} = expand_type(spec, env),
        is_atom(name) and is_list(args) do
      {{name, length(args)}, %{params: args, result: result}}
    end
    |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))
    |> Map.new(fn
      {key, [types]} -> {key, types}
      {key, _overloaded} -> {key, nil}
    end)
  end

  # The module's own `@type t`, so struct field types are known without
  # reading a .beam file (modules defined in .exs files have none).
  defp own_types(env) do
    for {:type, {:"::", _, [{:t, _, args}, body]}, _} <-
          Module.get_attribute(env.module, :type) || [],
        args in [[], nil],
        into: %{},
        do: {:t, expand_type(body, env)}
  end

  defp build_spec(env, {name, arity} = key, entries, contract, types) do
    clauses = for e <- entries, not e.head?, do: Map.take(e, [:args, :guards, :body, :line])
    # Bodyless heads come first in name resolution, then clause variables,
    # then named @spec arguments (`@spec f(xs :: [integer()])`) for positions
    # where every clause uses a pattern.
    {heads, rest} = Enum.split_with(entries, & &1.head?)

    spec_args =
      if types do
        # Only `name :: type` names a parameter: a paren-less `integer` would
        # otherwise look like a variable called `integer`.
        names =
          Enum.map(types.params, fn
            {:"::", _, [name, _type]} -> name
            _unnamed -> nil
          end)

        [%{args: names}]
      else
        []
      end

    params = param_names(heads ++ rest ++ spec_args, arity)
    contract = contract || %{requires: [], ensures: [], decreases: nil}
    contract? = contract.requires != [] or contract.ensures != []

    if contract? do
      if Enum.any?(entries, fn e -> Enum.any?(e.args, &match?({:\\, _, _}, &1)) end) do
        compile_error!(
          env,
          "default arguments are not supported on #{name}/#{arity}, which has contracts"
        )
      end

      if :result in params and contract.ensures != [] do
        compile_error!(env, "#{name}/#{arity} has contracts and cannot name a parameter `result`")
      end
    end

    %{
      module: env.module,
      file: env.file,
      line: hd(entries).line,
      name: name,
      arity: arity,
      key: key,
      kind: hd(entries).kind,
      params: params,
      clauses: clauses,
      requires: contract.requires,
      ensures: contract.ensures,
      decreases: contract.decreases,
      contract?: contract?,
      types: types
    }
  end

  defp param_names(entries, arity) do
    Enum.reduce(0..(arity - 1)//1, [], fn i, acc ->
      name =
        Enum.find_value(entries, fn e ->
          e.args |> Enum.at(i) |> strip_default() |> arg_name(acc)
        end)

      acc ++ [name || :"arg#{i + 1}"]
    end)
  end

  defp arg_name({v, _, ctx}, taken) when is_atom(v) and is_atom(ctx) do
    if not String.starts_with?(Atom.to_string(v), "_") and v not in taken, do: v
  end

  # `[h | t] = xs` or `xs = [h | t]` in a clause head.
  defp arg_name({:=, _, [a, b]}, taken), do: arg_name(a, taken) || arg_name(b, taken)

  defp arg_name(_, _), do: nil

  defp strip_default({:\\, _, [arg, _]}), do: arg
  defp strip_default(arg), do: arg

  defp wrapper(spec) do
    vars = Enum.map(spec.params, &Macro.var(&1, nil))
    result = Macro.var(:result, nil)
    fa = {spec.name, spec.arity}

    check = fn kind, expr, extra ->
      quote do
        unless unquote(expr) do
          raise Vex.ContractError,
            kind: unquote(kind),
            module: __MODULE__,
            function: unquote(fa),
            expr: unquote(Macro.to_string(expr)),
            file: unquote(spec.file),
            line: unquote(expr_line(expr) || spec.line),
            args: unquote(vars),
            result: unquote(extra)
        end
      end
    end

    requires = Enum.map(spec.requires, &check.(:requires, &1, nil))
    ensures = Enum.map(spec.ensures, &check.(:ensures, &1, quote(do: {:ok, unquote(result)})))

    body =
      quote do
        unquote_splicing(requires)
        unquote(result) = super(unquote_splicing(vars))
        unquote_splicing(ensures)
        unquote(result)
      end

    quote do
      defoverridable [{unquote(spec.name), unquote(spec.arity)}]
      unquote({spec.kind, [], [{spec.name, [], vars}, [do: body]]})
    end
  end

  defp expr_line({_, meta, _}) when is_list(meta), do: meta[:line]
  defp expr_line(_), do: nil

  @doc false
  def runtime_checks? do
    case Application.get_env(:vex, :runtime_checks) do
      nil -> mix_env() != :prod
      value -> value
    end
  end

  defp mix_env do
    mix = Mix

    if Code.ensure_loaded?(mix) and function_exported?(mix, :env, 0) do
      try do
        mix.env()
      rescue
        _ -> nil
      end
    end
  end

  defp compile_error!(env, message) do
    raise CompileError, file: env.file, line: env.line, description: message
  end
end
