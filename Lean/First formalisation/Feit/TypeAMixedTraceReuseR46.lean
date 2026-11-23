import Feit.TypeALinearMixedMatchedR44
import Feit.TypeAUnitaryMixedMatchedR44

/-! Reuse the six exact native original-coordinate trace definitions.
The private names were read from the .ilean inventories of the two passed
parents, not inferred from a desired trace statement. Each public definition
has exactly the parent's serialized type and value equal to its constant.
This exposes no new mathematical premise and replays no trace construction. -/
set_option Elab.async false

run_cmd Lean.Elab.Command.liftTermElabM do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Kernel checking must remain enabled"
  let rows := [
    (`_private.Feit.TypeALinearMixedMatchedR44, "TypeALinearMixedMatchedR44",
      `Feit.TypeAMixedTraceReuseR46.Linear),
    (`_private.Feit.TypeAUnitaryMixedMatchedR44, "TypeAUnitaryMixedMatchedR44",
      `Feit.TypeAMixedTraceReuseR46.Unitary)]
  for (privatePrefix, originalNamespace, publicNamespace) in rows do
    for (originalSuffix, publicSuffix) in
        [("originalNormalTrace", "normalTrace"),
         ("originalVaryingTrace", "varyingTrace"),
         ("originalOrdinaryTrace", "ordinaryTrace")] do
      let originalName := Lean.Name.str (Lean.Name.str (Lean.Name.str
        (Lean.Name.num privatePrefix 0) "Feit") originalNamespace) originalSuffix
      let aliasName := Lean.Name.str publicNamespace publicSuffix
      let .defnInfo original ← Lean.getConstInfo originalName
        | throwError "Expected the inventoried checked original trace definition"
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

run_cmd Lean.logInfo "TYPE_A_SIX_EXACT_TRACE_ALIASES_CHECKED"
