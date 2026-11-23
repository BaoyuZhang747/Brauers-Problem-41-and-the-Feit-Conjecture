import Feit.AxiomGate
import Feit.B3LinearOriginalSpectralDistinctR48
import Feit.B3LinearOriginalSixDistinctR48
import Feit.B3LinearOriginalGlobalSignRangesR48
import Feit.B3LinearOriginalSignGeneratorsR48
import Feit.B3LinearOriginalWholeGeneratorsR48
import Feit.B3LinearOriginalRangeCoverageR48

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

/-! New six-range components only. All mathematical parents actually passed.
The original three-corner source binding and the final six-family conclusion
remain separate. Controls are limited syntactic checks; bounded type reports
may contain qualified elisions. No whole manuscript coverage claim. -/

run_cmd do
  for declaration in #[`Feit.B3LinearOriginalSpectralDistinctR48.scalar_cross_zero, `Feit.B3LinearOriginalSpectralDistinctR48.original_spectral_characters_distinct, `Feit.B3LinearOriginalSixDistinctR48.original_corrected_central, `Feit.B3LinearOriginalSixDistinctR48.residual_values_injective, `Feit.B3LinearOriginalSixDistinctR48.original_six_injective, `Feit.B3LinearOriginalSixDistinctR48.original_six_image_card, `Feit.B3LinearOriginalGlobalSignRangesR48.globalProjector_idempotent, `Feit.B3LinearOriginalGlobalSignRangesR48.originalRangeEquiv, `Feit.B3LinearOriginalGlobalSignRangesR48.originalRange_irreducible, `Feit.B3LinearOriginalGlobalSignRangesR48.originalRange_character, `Feit.B3LinearOriginalGlobalSignRangesR48.globalProjector_scalar, `Feit.B3LinearOriginalSignGeneratorsR48.original_sign_pair_sum, `Feit.B3LinearOriginalSignGeneratorsR48.matrix_unit_sign_compress, `Feit.B3LinearOriginalSignGeneratorsR48.original_sign_pair_generates_one, `Feit.B3LinearOriginalSignGeneratorsR48.original_two_sign_generators, `Feit.B3LinearOriginalWholeGeneratorsR48.liftAdd, `Feit.B3LinearOriginalWholeGeneratorsR48.lift_mul, `Feit.B3LinearOriginalWholeGeneratorsR48.lift_one, `Feit.B3LinearOriginalWholeGeneratorsR48.original_one_shape_generators, `Feit.B3LinearOriginalWholeGeneratorsR48.original_three_shape_generators, `Feit.B3LinearOriginalRangeCoverageR48.original_nonzero_compression, `Feit.B3LinearOriginalRangeCoverageR48.original_range_equiv, `Feit.B3LinearOriginalRangeCoverageR48.original_constituent_is_signed_range] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.B3LinearOriginalSpectralDistinctR48
feit_assert_module_axioms Feit.B3LinearOriginalSixDistinctR48
feit_assert_module_axioms Feit.B3LinearOriginalGlobalSignRangesR48
feit_assert_module_axioms Feit.B3LinearOriginalSignGeneratorsR48
feit_assert_module_axioms Feit.B3LinearOriginalWholeGeneratorsR48
feit_assert_module_axioms Feit.B3LinearOriginalRangeCoverageR48

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSpectralDistinctR48.scalar_cross_zero
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSpectralDistinctR48.original_spectral_characters_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixDistinctR48.original_corrected_central
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixDistinctR48.residual_values_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixDistinctR48.original_six_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixDistinctR48.original_six_image_card
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalGlobalSignRangesR48.globalProjector_idempotent
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalGlobalSignRangesR48.originalRange_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalGlobalSignRangesR48.originalRange_character
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalGlobalSignRangesR48.globalProjector_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignGeneratorsR48.original_sign_pair_sum
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignGeneratorsR48.matrix_unit_sign_compress
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignGeneratorsR48.original_sign_pair_generates_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignGeneratorsR48.original_two_sign_generators
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWholeGeneratorsR48.lift_mul
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWholeGeneratorsR48.lift_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWholeGeneratorsR48.original_one_shape_generators
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWholeGeneratorsR48.original_three_shape_generators
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRangeCoverageR48.original_nonzero_compression
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRangeCoverageR48.original_range_equiv
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRangeCoverageR48.original_constituent_is_signed_range

feit_report_type Feit.B3LinearOriginalSpectralDistinctR48.original_spectral_characters_distinct
feit_report_type Feit.B3LinearOriginalSixDistinctR48.original_six_injective
feit_report_type Feit.B3LinearOriginalGlobalSignRangesR48.originalRange_character
feit_report_type Feit.B3LinearOriginalSignGeneratorsR48.original_two_sign_generators
feit_report_type Feit.B3LinearOriginalWholeGeneratorsR48.original_three_shape_generators
feit_report_type Feit.B3LinearOriginalRangeCoverageR48.original_constituent_is_signed_range

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearOriginalSpectralDistinctR48, `Feit.B3LinearOriginalSixDistinctR48, `Feit.B3LinearOriginalGlobalSignRangesR48, `Feit.B3LinearOriginalSignGeneratorsR48, `Feit.B3LinearOriginalWholeGeneratorsR48, `Feit.B3LinearOriginalRangeCoverageR48] do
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
