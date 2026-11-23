import Feit.AxiomGate
import Feit.F42FaithfulOriginalPopulationR55

/-! First new-only audit of the actual faithful F42 table population.
The retained original branch proofs are not re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.F42FaithfulOriginalPopulationR55.fixedElement,
      `Feit.F42FaithfulOriginalPopulationR55.fixedElement_order,
      `Feit.F42FaithfulOriginalPopulationR55.moved_row,
      `Feit.F42FaithfulOriginalPopulationR55.fixed_row,
      `Feit.F42FaithfulOriginalPopulationR55.outer_row,
      `Feit.F42FaithfulOriginalPopulationR55.row_relation,
      `Feit.F42FaithfulOriginalPopulationR55.original_faithful_relation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.F42FaithfulOriginalPopulationR55
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulOriginalPopulationR55.fixedElement_order
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulOriginalPopulationR55.moved_row
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulOriginalPopulationR55.fixed_row
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulOriginalPopulationR55.outer_row
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulOriginalPopulationR55.row_relation
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulOriginalPopulationR55.original_faithful_relation
feit_report_type Feit.F42FaithfulOriginalPopulationR55.fixedElement
#print Feit.F42FaithfulOriginalPopulationR55.fixedElement
feit_report_type Feit.F42FaithfulOriginalPopulationR55.fixedElement_order
#print Feit.F42FaithfulOriginalPopulationR55.fixedElement_order
feit_report_type Feit.F42FaithfulOriginalPopulationR55.moved_row
#print Feit.F42FaithfulOriginalPopulationR55.moved_row
feit_report_type Feit.F42FaithfulOriginalPopulationR55.fixed_row
#print Feit.F42FaithfulOriginalPopulationR55.fixed_row
feit_report_type Feit.F42FaithfulOriginalPopulationR55.outer_row
#print Feit.F42FaithfulOriginalPopulationR55.outer_row
feit_report_type Feit.F42FaithfulOriginalPopulationR55.row_relation
#print Feit.F42FaithfulOriginalPopulationR55.row_relation
feit_report_type Feit.F42FaithfulOriginalPopulationR55.original_faithful_relation
#print Feit.F42FaithfulOriginalPopulationR55.original_faithful_relation
feit_report_type Feit.F42FaithfulOriginalPopulationR55.Geometry
feit_report_type Feit.F42FaithfulOriginalPopulationR55.TableData

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.F42FaithfulOriginalPopulationR55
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
