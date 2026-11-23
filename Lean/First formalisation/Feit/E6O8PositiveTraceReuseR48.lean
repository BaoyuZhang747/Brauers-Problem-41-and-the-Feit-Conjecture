import Feit.E6O8PositivePairConclusionR46

/-! Exact reuse of the native original-coordinate normal trace. The private
name is pinned by the passed parent's .ilean declaration inventory. The
public definition has the identical serialized telescope and is exactly
the existing safe constant; no trace construction or mathematical premise
is repeated. Kernel checking remains enabled. -/
set_option Elab.async false

run_cmd Lean.Elab.Command.liftTermElabM do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Kernel checking must remain enabled"
  let originalName := Lean.Name.str (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.Feit.E6O8PositivePairConclusionR46 0) "Feit")
    "E6O8PositivePairConclusionR46") "originalNormalTrace"
  let aliasName := `Feit.E6O8PositiveTraceReuseR48.normalTrace
  let .defnInfo original ← Lean.getConstInfo originalName
    | throwError "Expected the inventoried checked original normal trace"
  unless original.safety == .safe do
    throwError "Expected a safe original definition"
  let value := Lean.mkConst originalName (original.levelParams.map Lean.Level.param)
  Lean.addDecl (.defnDecl {
    name := aliasName, levelParams := original.levelParams,
    type := original.type, value := value,
    hints := .regular (original.hints.getHeightEx + 1), safety := original.safety
  }) (forceExpose := true)
  let .defnInfo reused ← Lean.getConstInfo aliasName
    | throwError "Expected an exact definition alias"
  unless reused.levelParams == original.levelParams && reused.type == original.type do
    throwError "The alias changed the exact original type or universe parameters"
  unless reused.value == value && reused.safety == original.safety do
    throwError "The alias is not exactly the safe original checked constant"

run_cmd Lean.logInfo "E6_ORIGINAL_NORMAL_TRACE_EXACT_ALIAS_CHECKED"
