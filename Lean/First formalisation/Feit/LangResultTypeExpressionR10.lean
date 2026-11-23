import Feit.SpecialLinearConjugateLangTransportInferredR9
import Feit.SpecialLinearConjugateLangResultTypeR9
import Lean

/-! Work-only structural expression inventory of two already passed
declarations. This performs no definitional equality test, normalization,
proof construction, source modification, or acceptance decision. -/
open Lean Elab Command
set_option maxHeartbeats 800000

run_cmd do
  let env ← getEnv
  let inferredName := `Feit.SpecialLinearConjugateLangTransportInferredR9.comparison
  let originalName := `Feit.SpecialLinearConjugateLangResultTypeR9.OriginalResult
  for name in [inferredName, originalName] do
    let some info := env.find? name | throwError "Missing exact declaration {name}"
    logInfo m!"LANG_STRUCTURAL_NAME {reprStr info.name}"
    logInfo m!"LANG_STRUCTURAL_LEVELS {reprStr info.levelParams}"
    logInfo m!"LANG_STRUCTURAL_TYPE {reprStr info.type}"
    if name == originalName then
      match info with
      | .defnInfo val => logInfo m!"LANG_STRUCTURAL_VALUE {reprStr val.value}"
      | _ => throwError "OriginalResult must be an actual definition"

