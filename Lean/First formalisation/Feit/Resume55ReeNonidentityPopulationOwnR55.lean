import Feit.AxiomGate
import Feit.ReeNonidentityPopulationR55

/-! Focused new-only audit of actual nonidentity Ree integration.
Retained generic original callers are not replayed or re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.ReeNonidentityPopulationR55.g5Degree,
      `Feit.ReeNonidentityPopulationR55.g5_degree_injective,
      `Feit.ReeNonidentityPopulationR55.g5_unique_by_degree,
      `Feit.ReeNonidentityPopulationR55.g5_coefficient_fixed,
      `Feit.ReeNonidentityPopulationR55.g5_domain_fixed,
      `Feit.ReeNonidentityPopulationR55.g5_values_fixed,
      `Feit.ReeNonidentityPopulationR55.g5_rational,
      `Feit.ReeNonidentityPopulationR55.g5_row_relation,
      `Feit.ReeNonidentityPopulationR55.g5_prescribed_relation,
      `Feit.ReeNonidentityPopulationR55.ProperFamily,
      `Feit.ReeNonidentityPopulationR55.proper_family_card,
      `Feit.ReeNonidentityPopulationR55.ProperData,
      `Feit.ReeNonidentityPopulationR55.original_nonidentity_relation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeNonidentityPopulationR55
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.g5_degree_injective
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.g5_unique_by_degree
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.g5_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.g5_domain_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.g5_values_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.g5_rational
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.g5_row_relation
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.g5_prescribed_relation
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.proper_family_card
feit_assert_no_direct_conclusion_hypothesis Feit.ReeNonidentityPopulationR55.original_nonidentity_relation
feit_report_type Feit.ReeNonidentityPopulationR55.g5Degree
#print Feit.ReeNonidentityPopulationR55.g5Degree
feit_report_type Feit.ReeNonidentityPopulationR55.g5_degree_injective
#print Feit.ReeNonidentityPopulationR55.g5_degree_injective
feit_report_type Feit.ReeNonidentityPopulationR55.g5_unique_by_degree
#print Feit.ReeNonidentityPopulationR55.g5_unique_by_degree
feit_report_type Feit.ReeNonidentityPopulationR55.g5_coefficient_fixed
#print Feit.ReeNonidentityPopulationR55.g5_coefficient_fixed
feit_report_type Feit.ReeNonidentityPopulationR55.g5_domain_fixed
#print Feit.ReeNonidentityPopulationR55.g5_domain_fixed
feit_report_type Feit.ReeNonidentityPopulationR55.g5_values_fixed
#print Feit.ReeNonidentityPopulationR55.g5_values_fixed
feit_report_type Feit.ReeNonidentityPopulationR55.g5_rational
#print Feit.ReeNonidentityPopulationR55.g5_rational
feit_report_type Feit.ReeNonidentityPopulationR55.g5_row_relation
#print Feit.ReeNonidentityPopulationR55.g5_row_relation
feit_report_type Feit.ReeNonidentityPopulationR55.g5_prescribed_relation
#print Feit.ReeNonidentityPopulationR55.g5_prescribed_relation
feit_report_type Feit.ReeNonidentityPopulationR55.ProperFamily
#print Feit.ReeNonidentityPopulationR55.ProperFamily
feit_report_type Feit.ReeNonidentityPopulationR55.proper_family_card
#print Feit.ReeNonidentityPopulationR55.proper_family_card
feit_report_type Feit.ReeNonidentityPopulationR55.ProperData
#print Feit.ReeNonidentityPopulationR55.ProperData
feit_report_type Feit.ReeNonidentityPopulationR55.original_nonidentity_relation
#print Feit.ReeNonidentityPopulationR55.original_nonidentity_relation
feit_report_type Feit.ReeNonidentityPopulationR55.G5Dictionary
feit_report_type Feit.ReeNonidentityPopulationR55.SeriesDictionary

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.ReeNonidentityPopulationR55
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
