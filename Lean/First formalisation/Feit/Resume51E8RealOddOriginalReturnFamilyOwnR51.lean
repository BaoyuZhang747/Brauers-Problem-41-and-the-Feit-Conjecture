import Feit.AxiomGate
import Feit.E8RealOddOriginalJordanNormalizerR50
import Feit.E8RealOddOriginalReturnFamilyR51

/-! First focused audit of the retained, previously unaudited canonical
normalizer constructor and the new same-character universal return family.
Earlier six-module return and equal-real-field audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8RealOddOriginalJordanNormalizerR50.original_normalizer_pair_classification,
      `Feit.E8RealOddOriginalJordanNormalizerR50.originalJordanSource,
      `Feit.E8RealOddOriginalReturnFamilyR51.original_all_returns,
      `Feit.E8RealOddOriginalReturnFamilyR51.original_coefficient_fixedness,
      `Feit.E8RealOddOriginalReturnFamilyR51.original_field_power_fixedness,
      `Feit.E8RealOddOriginalReturnFamilyR51.original_field_equality_and_reality] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalJordanNormalizerR50
feit_assert_module_axioms Feit.E8RealOddOriginalReturnFamilyR51

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8RealOddOriginalJordanNormalizerR50,
      `Feit.E8RealOddOriginalReturnFamilyR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName}: {declaration} kind={kind}"

feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalJordanNormalizerR50.original_normalizer_pair_classification
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalJordanNormalizerR50.originalJordanSource
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalReturnFamilyR51.original_all_returns
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalReturnFamilyR51.original_coefficient_fixedness
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalReturnFamilyR51.original_field_power_fixedness
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalReturnFamilyR51.original_field_equality_and_reality
feit_report_type Feit.E8RealOddOriginalJordanNormalizerR50.original_normalizer_pair_classification
feit_report_type Feit.E8RealOddOriginalJordanNormalizerR50.originalJordanSource
feit_report_type Feit.E8RealOddOriginalReturnFamilyR51.original_all_returns
feit_report_type Feit.E8RealOddOriginalReturnFamilyR51.original_coefficient_fixedness
feit_report_type Feit.E8RealOddOriginalReturnFamilyR51.original_field_power_fixedness
feit_report_type Feit.E8RealOddOriginalReturnFamilyR51.original_field_equality_and_reality
set_option pp.proofs true in
#print Feit.E8RealOddOriginalJordanNormalizerR50.originalJordanSource
set_option pp.proofs true in
#print Feit.E8RealOddOriginalReturnFamilyR51.original_all_returns
