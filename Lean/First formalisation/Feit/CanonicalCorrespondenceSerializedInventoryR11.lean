import Feit.TypeAOrderedCanonicalTorusCorrespondenceR11
import Lean

/-! Read only the exact selected imported module's serialized names.
No proof, reduction, unification or canonical-correspondence inhabitant. -/
open Lean Elab Command

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TypeAOrderedCanonicalTorusCorrespondenceR11
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing exact canonical module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing canonical serialized module data"
  if moduleData.constNames.isEmpty then
    throwError "Empty canonical serialized inventory"
  for declaration in moduleData.constNames do
    unless environment.contains declaration do
      throwError "Missing serialized constant {declaration}"
    logInfo m!"CANONICAL_SERIALIZED_NAME {declaration}"
  logInfo m!"CANONICAL_SERIALIZED_COUNT {moduleData.constNames.size}"
