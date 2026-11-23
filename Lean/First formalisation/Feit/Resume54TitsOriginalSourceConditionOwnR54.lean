import Feit.AxiomGate
import Feit.TitsOriginalSourceConditionR54

/-! First new-only audit of the Tits actual-row to source-condition composition.
The retained all-row proof and transport/trace parents are not re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TitsOriginalSourceConditionR54.full_stabilizer,
      `Feit.TitsOriginalSourceConditionR54.source_condition,
      `Feit.TitsOriginalSourceConditionR54.has_source_of_cover_equiv] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TitsOriginalSourceConditionR54
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalSourceConditionR54.full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalSourceConditionR54.source_condition
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalSourceConditionR54.has_source_of_cover_equiv
feit_report_type Feit.TitsOriginalSourceConditionR54.PublishedData
feit_report_type Feit.TitsOriginalSourceConditionR54.full_stabilizer
feit_report_type Feit.TitsOriginalSourceConditionR54.source_condition
feit_report_type Feit.TitsOriginalSourceConditionR54.has_source_of_cover_equiv
#print Feit.TitsOriginalSourceConditionR54.full_stabilizer
#print Feit.TitsOriginalSourceConditionR54.source_condition
#print Feit.TitsOriginalSourceConditionR54.has_source_of_cover_equiv

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TitsOriginalSourceConditionR54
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
