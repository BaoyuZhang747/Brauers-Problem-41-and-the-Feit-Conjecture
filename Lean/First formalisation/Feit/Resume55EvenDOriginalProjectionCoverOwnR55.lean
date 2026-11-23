import Feit.AxiomGate
import Feit.EvenDOriginalProjectionCoverR55

/-! First new-only raw-case application audit. Retained endpoints are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDOriginalProjectionCoverR55.modelCoverEquiv,
      `Feit.EvenDOriginalProjectionCoverR55.projection_modelCoverEquiv,
      `Feit.EvenDOriginalProjectionCoverR55.modelOrdinary,
      `Feit.EvenDOriginalProjectionCoverR55.modelOrdinary_character,
      `Feit.EvenDOriginalProjectionCoverR55.primitive_prescribed_cover_clause] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalProjectionCoverR55
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProjectionCoverR55.modelCoverEquiv
feit_report_type Feit.EvenDOriginalProjectionCoverR55.modelCoverEquiv
#print Feit.EvenDOriginalProjectionCoverR55.modelCoverEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProjectionCoverR55.projection_modelCoverEquiv
feit_report_type Feit.EvenDOriginalProjectionCoverR55.projection_modelCoverEquiv
#print Feit.EvenDOriginalProjectionCoverR55.projection_modelCoverEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProjectionCoverR55.modelOrdinary
feit_report_type Feit.EvenDOriginalProjectionCoverR55.modelOrdinary
#print Feit.EvenDOriginalProjectionCoverR55.modelOrdinary
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProjectionCoverR55.modelOrdinary_character
feit_report_type Feit.EvenDOriginalProjectionCoverR55.modelOrdinary_character
#print Feit.EvenDOriginalProjectionCoverR55.modelOrdinary_character
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProjectionCoverR55.primitive_prescribed_cover_clause
feit_report_type Feit.EvenDOriginalProjectionCoverR55.primitive_prescribed_cover_clause
#print Feit.EvenDOriginalProjectionCoverR55.primitive_prescribed_cover_clause

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDOriginalProjectionCoverR55
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
