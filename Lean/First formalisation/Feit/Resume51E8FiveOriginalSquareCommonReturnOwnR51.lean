import Feit.AxiomGate
import Feit.E8FiveOriginalSquareCommonReturnR51

/-! First new-only audit of the original same lower and square common-return bridge.
The exact successful mathematical parent is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 5000
run_cmd do
  for declaration in #[
    `Feit.E8FiveOriginalSquareCommonReturnR51.original_lower_return,
    `Feit.E8FiveOriginalSquareCommonReturnR51.original_square_common_return] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8FiveOriginalSquareCommonReturnR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalSquareCommonReturnR51.original_lower_return
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalSquareCommonReturnR51.original_square_common_return
feit_report_type Feit.E8FiveOriginalSquareCommonReturnR51.original_lower_return
feit_report_type Feit.E8FiveOriginalSquareCommonReturnR51.original_square_common_return

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8FiveOriginalSquareCommonReturnR51
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
