import Lean
import Feit.CompactSupportEquivariantContextR9

open Lean Elab Command

/-! Read only the exact serialized declaration inventories of this generic compact-support import.
No mathematical declarations, axiom exceptions or acceptance predicates. -/
run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.CompactSupportEquivariantContextR9] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing exact imported module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing serialized module data {moduleName}"
    if moduleData.constNames.isEmpty then
      throwError "Empty serialized module {moduleName}"
    for declaration in moduleData.constNames do
      let some info := environment.find? declaration
        | throwError "Missing serialized constant {declaration}"
      let kind := match info with
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "definition"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quotient"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
      logInfo m!"FEIT_877_SERIALIZED {moduleName} {declaration} {kind}"
    logInfo m!"FEIT_877_INVENTORY_COUNT {moduleName} {moduleData.constNames.size}"
