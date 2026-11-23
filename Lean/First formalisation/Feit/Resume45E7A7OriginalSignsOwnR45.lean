import Feit.AxiomGate
import Feit.E7A7OriginalSignedCharactersR44
import Feit.E7A7OriginalFrobeniusDefectR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Six NEW original A7 sign modules only. Fifteen selected direct-premise
checks are limited diagnostics; the two type reports can contain deep-term
elisions. Selected serialized values and module inventories are inspected. Earlier
A7/diagonal/census audits are reused, not repeated. Source
applicability and actual two-form exhaustion remain separate obligations. -/
run_cmd do
  for declaration in #[`Feit.E7A7OriginalCentralSignR44.square_label_order, `Feit.E7A7OriginalCentralSignR44.evaluation_order, `Feit.E7A7OriginalCentralSignR44.full_two_part_value, `Feit.E7A7OriginalCentralSignR44.dual_full_two_part_value, `Feit.E7A7OriginalCentralSignR44.original_constituent_negative, `Feit.E7A7OriginalCentralSignR44.original_constituent_positive, `Feit.E7A7OriginalFrobeniusDefectR44.split_defect, `Feit.E7A7OriginalFrobeniusDefectR44.unitary_defect, `Feit.E7A7OriginalFrobeniusDefectR44.signs_opposite, `Feit.E7A7OriginalFormSignR44.original_form_sign, `Feit.E7A7OriginalSignedSeriesR44.original_signed_series, `Feit.E7A7OriginalCentralFaithfulnessR44.center_eq_one_or, `Feit.E7A7OriginalCentralFaithfulnessR44.trivial_center_of_positive, `Feit.E7A7OriginalCentralFaithfulnessR44.faithful_center_of_negative, `Feit.E7A7OriginalSignedCharactersR44.original_signed_characters] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A7OriginalCentralSignR44
feit_assert_module_axioms Feit.E7A7OriginalFrobeniusDefectR44
feit_assert_module_axioms Feit.E7A7OriginalFormSignR44
feit_assert_module_axioms Feit.E7A7OriginalSignedSeriesR44
feit_assert_module_axioms Feit.E7A7OriginalCentralFaithfulnessR44
feit_assert_module_axioms Feit.E7A7OriginalSignedCharactersR44
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalCentralSignR44.square_label_order
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalCentralSignR44.evaluation_order
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalCentralSignR44.full_two_part_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalCentralSignR44.dual_full_two_part_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalCentralSignR44.original_constituent_negative
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalCentralSignR44.original_constituent_positive
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalFrobeniusDefectR44.split_defect
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalFrobeniusDefectR44.unitary_defect
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalFrobeniusDefectR44.signs_opposite
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalFormSignR44.original_form_sign
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalSignedSeriesR44.original_signed_series
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalCentralFaithfulnessR44.center_eq_one_or
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalCentralFaithfulnessR44.trivial_center_of_positive
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalCentralFaithfulnessR44.faithful_center_of_negative
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalSignedCharactersR44.original_signed_characters
feit_report_type Feit.E7A7OriginalCentralSignR44.full_two_part_value
feit_report_type Feit.E7A7OriginalSignedCharactersR44.original_signed_characters

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A7OriginalCentralSignR44, `Feit.E7A7OriginalFrobeniusDefectR44, `Feit.E7A7OriginalFormSignR44, `Feit.E7A7OriginalSignedSeriesR44, `Feit.E7A7OriginalCentralFaithfulnessR44, `Feit.E7A7OriginalSignedCharactersR44] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
