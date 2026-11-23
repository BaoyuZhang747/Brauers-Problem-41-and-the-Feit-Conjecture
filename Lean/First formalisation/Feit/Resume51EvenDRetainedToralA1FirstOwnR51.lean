import Feit.AxiomGate
import Feit.EvenDTrialityToralOriginalLiftsR44
import Feit.EvenDTrialityToralOriginalBorelVectorR44
import Feit.EvenDTrialityToralPinnedSchemeR44
import Feit.EvenDTrialityToralOuterComplementR44
import Feit.EvenDTrialityToralFixedPointComplementR44
import Feit.EvenDTrialityToralFullStabilizerR44
import Feit.EvenDTrialityToralSelectedRadicalR44
import Feit.EvenDTrialityToralOuterImageR44
import Feit.EvenDTrialityToralComparisonMatchedR45
import Feit.EvenDTrialityToralParameterLineR45
import Feit.EvenDTrialityA1OriginalLiftsR45
import Feit.EvenDTrialityA1PinnedTransportR45
import Feit.EvenDTrialityToralOriginalLowerActionR45
import Feit.EvenDTrialityA1PinnedSchemeR45
import Feit.EvenDTrialityA1OriginalRadicalR45

/-! First declaration audit of the retained R44/R45 toral and A1 cohort.
No mathematical source is rebuilt or changed; prior audited root certificates are excluded. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 16000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDTrialityToralOriginalLiftsR44.iterate_covariance,
      `Feit.EvenDTrialityToralOriginalLiftsR44.iterate_regular,
      `Feit.EvenDTrialityToralOriginalLiftsR44.correction_unique,
      `Feit.EvenDTrialityToralOriginalLiftsR44.correcting_power,
      `Feit.EvenDTrialityToralOriginalLiftsR44.original_relations,
      `Feit.EvenDTrialityToralOriginalBorelVectorR44.original_parameter_regular_vector,
      `Feit.EvenDTrialityToralPinnedSchemeR44.rootEnd,
      `Feit.EvenDTrialityToralPinnedSchemeR44.correctedField,
      `Feit.EvenDTrialityToralPinnedSchemeR44.original_scheme_relations,
      `Feit.EvenDTrialityToralOuterComplementR44.generated,
      `Feit.EvenDTrialityToralOuterComplementR44.original_outer_kernel,
      `Feit.EvenDTrialityToralOuterComplementR44.generated_inner_intersection,
      `Feit.EvenDTrialityToralFixedPointComplementR44.original_finite_relations,
      `Feit.EvenDTrialityToralFixedPointComplementR44.original_true_complement,
      `Feit.EvenDTrialityToralFullStabilizerR44.originalImage,
      `Feit.EvenDTrialityToralFullStabilizerR44.inner_le_image,
      `Feit.EvenDTrialityToralFullStabilizerR44.original_outer_image,
      `Feit.EvenDTrialityToralFullStabilizerR44.original_image_full_stabilizer,
      `Feit.EvenDTrialityToralFullStabilizerR44.fullRealization,
      `Feit.EvenDTrialityToralFullStabilizerR44.fullRealization_field,
      `Feit.EvenDTrialityToralSelectedRadicalR44.original_selected_radical_action,
      `Feit.EvenDTrialityToralOuterImageR44.subgroup_from_full_graph,
      `Feit.EvenDTrialityToralOuterImageR44.original_generated_image,
      `Feit.EvenDTrialityToralOuterImageR44.actual_outer_image,
      `Feit.EvenDTrialityToralOuterImageR44.fullRealization,
      `Feit.EvenDTrialityToralComparisonMatchedR45.exists_original_matched_from_normal_comparison,
      `Feit.EvenDTrialityToralParameterLineR45.torusOperators,
      `Feit.EvenDTrialityToralParameterLineR45.original_lower_line_invariant,
      `Feit.EvenDTrialityA1OriginalLiftsR45.original_relations,
      `Feit.EvenDTrialityA1PinnedTransportR45.reflectionB,
      `Feit.EvenDTrialityA1PinnedTransportR45.reflectionAlpha2,
      `Feit.EvenDTrialityA1PinnedTransportR45.alpha2,
      `Feit.EvenDTrialityA1PinnedTransportR45.word,
      `Feit.EvenDTrialityA1PinnedTransportR45.selectedParabolic,
      `Feit.EvenDTrialityA1PinnedTransportR45.words_orthogonal,
      `Feit.EvenDTrialityA1PinnedTransportR45.words_commute_triality,
      `Feit.EvenDTrialityA1PinnedTransportR45.chosenWord,
      `Feit.EvenDTrialityA1PinnedTransportR45.original_fixed_root_parabolic,
      `Feit.EvenDTrialityToralOriginalLowerActionR45.exists_original_lower_action,
      `Feit.EvenDTrialityA1PinnedSchemeR45.original_scheme_relations,
      `Feit.EvenDTrialityA1OriginalRadicalR45.original_A1_radical] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDTrialityToralOriginalLiftsR44
feit_assert_module_axioms Feit.EvenDTrialityToralOriginalBorelVectorR44
feit_assert_module_axioms Feit.EvenDTrialityToralPinnedSchemeR44
feit_assert_module_axioms Feit.EvenDTrialityToralOuterComplementR44
feit_assert_module_axioms Feit.EvenDTrialityToralFixedPointComplementR44
feit_assert_module_axioms Feit.EvenDTrialityToralFullStabilizerR44
feit_assert_module_axioms Feit.EvenDTrialityToralSelectedRadicalR44
feit_assert_module_axioms Feit.EvenDTrialityToralOuterImageR44
feit_assert_module_axioms Feit.EvenDTrialityToralComparisonMatchedR45
feit_assert_module_axioms Feit.EvenDTrialityToralParameterLineR45
feit_assert_module_axioms Feit.EvenDTrialityA1OriginalLiftsR45
feit_assert_module_axioms Feit.EvenDTrialityA1PinnedTransportR45
feit_assert_module_axioms Feit.EvenDTrialityToralOriginalLowerActionR45
feit_assert_module_axioms Feit.EvenDTrialityA1PinnedSchemeR45
feit_assert_module_axioms Feit.EvenDTrialityA1OriginalRadicalR45
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOriginalLiftsR44.iterate_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOriginalLiftsR44.iterate_regular
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOriginalLiftsR44.correction_unique
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOriginalLiftsR44.correcting_power
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOriginalLiftsR44.original_relations
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOriginalBorelVectorR44.original_parameter_regular_vector
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralPinnedSchemeR44.original_scheme_relations
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOuterComplementR44.original_outer_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOuterComplementR44.generated_inner_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralFixedPointComplementR44.original_finite_relations
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralFixedPointComplementR44.original_true_complement
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralFullStabilizerR44.inner_le_image
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralFullStabilizerR44.original_outer_image
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralFullStabilizerR44.original_image_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralFullStabilizerR44.fullRealization_field
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralSelectedRadicalR44.original_selected_radical_action
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOuterImageR44.subgroup_from_full_graph
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOuterImageR44.original_generated_image
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOuterImageR44.actual_outer_image
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralComparisonMatchedR45.exists_original_matched_from_normal_comparison
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralParameterLineR45.original_lower_line_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1OriginalLiftsR45.original_relations
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1PinnedTransportR45.words_orthogonal
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1PinnedTransportR45.words_commute_triality
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1PinnedTransportR45.original_fixed_root_parabolic
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityToralOriginalLowerActionR45.exists_original_lower_action
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1PinnedSchemeR45.original_scheme_relations
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1OriginalRadicalR45.original_A1_radical
feit_report_type Feit.EvenDTrialityToralOriginalLiftsR44.iterate_covariance
feit_report_type Feit.EvenDTrialityToralOriginalLiftsR44.iterate_regular
feit_report_type Feit.EvenDTrialityToralOriginalLiftsR44.correction_unique
feit_report_type Feit.EvenDTrialityToralOriginalLiftsR44.correcting_power
feit_report_type Feit.EvenDTrialityToralOriginalLiftsR44.original_relations
feit_report_type Feit.EvenDTrialityToralOriginalBorelVectorR44.original_parameter_regular_vector
feit_report_type Feit.EvenDTrialityToralPinnedSchemeR44.rootEnd
feit_report_type Feit.EvenDTrialityToralPinnedSchemeR44.correctedField
feit_report_type Feit.EvenDTrialityToralPinnedSchemeR44.original_scheme_relations
feit_report_type Feit.EvenDTrialityToralOuterComplementR44.generated
feit_report_type Feit.EvenDTrialityToralOuterComplementR44.original_outer_kernel
feit_report_type Feit.EvenDTrialityToralOuterComplementR44.generated_inner_intersection
feit_report_type Feit.EvenDTrialityToralFixedPointComplementR44.original_finite_relations
feit_report_type Feit.EvenDTrialityToralFixedPointComplementR44.original_true_complement
feit_report_type Feit.EvenDTrialityToralFullStabilizerR44.originalImage
feit_report_type Feit.EvenDTrialityToralFullStabilizerR44.inner_le_image
feit_report_type Feit.EvenDTrialityToralFullStabilizerR44.original_outer_image
feit_report_type Feit.EvenDTrialityToralFullStabilizerR44.original_image_full_stabilizer
feit_report_type Feit.EvenDTrialityToralFullStabilizerR44.fullRealization
feit_report_type Feit.EvenDTrialityToralFullStabilizerR44.fullRealization_field
feit_report_type Feit.EvenDTrialityToralSelectedRadicalR44.original_selected_radical_action
feit_report_type Feit.EvenDTrialityToralOuterImageR44.subgroup_from_full_graph
feit_report_type Feit.EvenDTrialityToralOuterImageR44.original_generated_image
feit_report_type Feit.EvenDTrialityToralOuterImageR44.actual_outer_image
feit_report_type Feit.EvenDTrialityToralOuterImageR44.fullRealization
feit_report_type Feit.EvenDTrialityToralComparisonMatchedR45.exists_original_matched_from_normal_comparison
feit_report_type Feit.EvenDTrialityToralParameterLineR45.torusOperators
feit_report_type Feit.EvenDTrialityToralParameterLineR45.original_lower_line_invariant
feit_report_type Feit.EvenDTrialityA1OriginalLiftsR45.original_relations
feit_report_type Feit.EvenDTrialityA1PinnedTransportR45.reflectionB
feit_report_type Feit.EvenDTrialityA1PinnedTransportR45.reflectionAlpha2
feit_report_type Feit.EvenDTrialityA1PinnedTransportR45.alpha2
feit_report_type Feit.EvenDTrialityA1PinnedTransportR45.word
feit_report_type Feit.EvenDTrialityA1PinnedTransportR45.selectedParabolic
feit_report_type Feit.EvenDTrialityA1PinnedTransportR45.words_orthogonal
feit_report_type Feit.EvenDTrialityA1PinnedTransportR45.words_commute_triality
feit_report_type Feit.EvenDTrialityA1PinnedTransportR45.chosenWord
feit_report_type Feit.EvenDTrialityA1PinnedTransportR45.original_fixed_root_parabolic
feit_report_type Feit.EvenDTrialityToralOriginalLowerActionR45.exists_original_lower_action
feit_report_type Feit.EvenDTrialityA1PinnedSchemeR45.original_scheme_relations
feit_report_type Feit.EvenDTrialityA1OriginalRadicalR45.original_A1_radical

run_cmd do
  let environment ← getEnv
  for moduleName in #[
      `Feit.EvenDTrialityToralOriginalLiftsR44,
      `Feit.EvenDTrialityToralOriginalBorelVectorR44,
      `Feit.EvenDTrialityToralPinnedSchemeR44,
      `Feit.EvenDTrialityToralOuterComplementR44,
      `Feit.EvenDTrialityToralFixedPointComplementR44,
      `Feit.EvenDTrialityToralFullStabilizerR44,
      `Feit.EvenDTrialityToralSelectedRadicalR44,
      `Feit.EvenDTrialityToralOuterImageR44,
      `Feit.EvenDTrialityToralComparisonMatchedR45,
      `Feit.EvenDTrialityToralParameterLineR45,
      `Feit.EvenDTrialityA1OriginalLiftsR45,
      `Feit.EvenDTrialityA1PinnedTransportR45,
      `Feit.EvenDTrialityToralOriginalLowerActionR45,
      `Feit.EvenDTrialityA1PinnedSchemeR45,
      `Feit.EvenDTrialityA1OriginalRadicalR45] do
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
