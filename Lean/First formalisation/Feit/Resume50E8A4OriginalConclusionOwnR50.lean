import Feit.AxiomGate
import Feit.E8A4OriginalCenterCoordinatesR50
import Feit.E8A4OriginalTurnCoordinatesR50
import Feit.E8A4OriginalRepresentativesR50
import Feit.E8A4OriginalConclusionR50

/-! First audit only for the original centre coordinates, ambient turn lift,
every-representative bridge and whole conclusion consumer. Earlier native
lattice, root-word and centre-action audits are not replayed. Exact original
algebraic root/torus/source applicability remains independently reviewed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8A4OriginalCenterCoordinatesR50.OriginalQuotient,
      `Feit.E8A4OriginalCenterCoordinatesR50.latticeProjection,
      `Feit.E8A4OriginalCenterCoordinatesR50.latticeProjection_surjective,
      `Feit.E8A4OriginalCenterCoordinatesR50.latticeProjection_kernel,
      `Feit.E8A4OriginalCenterCoordinatesR50.centerInclusion,
      `Feit.E8A4OriginalCenterCoordinatesR50.centerInclusion_injective,
      `Feit.E8A4OriginalCenterCoordinatesR50.originalCenterPoints,
      `Feit.E8A4OriginalCenterCoordinatesR50.originalCenterPoints_value,
      `Feit.E8A4OriginalCenterCoordinatesR50.originalCenterSource,
      `Feit.E8A4OriginalCenterCoordinatesR50.originalQuotientCoordinate,
      `Feit.E8A4OriginalCenterCoordinatesR50.original_weights_projection,
      `Feit.E8A4OriginalCenterCoordinatesR50.original_quotient_evaluation_covariance,
      `Feit.E8A4OriginalCenterCoordinatesR50.original_center_card,
      `Feit.E8A4OriginalTurnCoordinatesR50.five_smul_mem_rootPair,
      `Feit.E8A4OriginalTurnCoordinatesR50.five_smul_injective,
      `Feit.E8A4OriginalTurnCoordinatesR50.weight_hom_ext,
      `Feit.E8A4OriginalTurnCoordinatesR50.original_word_representative,
      `Feit.E8A4OriginalTurnCoordinatesR50.original_turn_representative,
      `Feit.E8A4OriginalTurnCoordinatesR50.original_normalized_turn,
      `Feit.E8A4OriginalRepresentativesR50.original_coordinate_form,
      `Feit.E8A4OriginalRepresentativesR50.original_simple_representatives,
      `Feit.E8A4OriginalRepresentativesR50.original_turn_in_weyl,
      `Feit.E8A4OriginalRepresentativesR50.original_every_representative_normalizes,
      `Feit.E8A4OriginalRepresentativesR50.intersectionAction,
      `Feit.E8A4OriginalRepresentativesR50.original_every_representative_generates,
      `Feit.E8A4OriginalRepresentativesR50.original_normalizer_cyclic_four,
      `Feit.E8A4OriginalConclusionR50.naturalCenterPoints,
      `Feit.E8A4OriginalConclusionR50.naturalCenterPoints_value,
      `Feit.E8A4OriginalConclusionR50.natural_center_kernel,
      `Feit.E8A4OriginalConclusionR50.naturalCenterAction,
      `Feit.E8A4OriginalConclusionR50.naturalCenterAction_value,
      `Feit.E8A4OriginalConclusionR50.original_natural_center_action_faithful,
      `Feit.E8A4OriginalConclusionR50.original_a4_normalizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4OriginalCenterCoordinatesR50
feit_assert_module_axioms Feit.E8A4OriginalTurnCoordinatesR50
feit_assert_module_axioms Feit.E8A4OriginalRepresentativesR50
feit_assert_module_axioms Feit.E8A4OriginalConclusionR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterCoordinatesR50.latticeProjection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterCoordinatesR50.latticeProjection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterCoordinatesR50.centerInclusion_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterCoordinatesR50.originalCenterPoints_value
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterCoordinatesR50.original_weights_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterCoordinatesR50.original_quotient_evaluation_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterCoordinatesR50.original_center_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalTurnCoordinatesR50.five_smul_mem_rootPair
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalTurnCoordinatesR50.five_smul_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalTurnCoordinatesR50.weight_hom_ext
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalTurnCoordinatesR50.original_word_representative
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalTurnCoordinatesR50.original_turn_representative
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalTurnCoordinatesR50.original_normalized_turn
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRepresentativesR50.original_coordinate_form
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRepresentativesR50.original_simple_representatives
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRepresentativesR50.original_turn_in_weyl
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRepresentativesR50.original_every_representative_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRepresentativesR50.original_every_representative_generates
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRepresentativesR50.original_normalizer_cyclic_four
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalConclusionR50.naturalCenterPoints_value
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalConclusionR50.natural_center_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalConclusionR50.naturalCenterAction_value
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalConclusionR50.original_natural_center_action_faithful
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalConclusionR50.original_a4_normalizer
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.OriginalQuotient
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.latticeProjection
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.latticeProjection_surjective
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.latticeProjection_kernel
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.centerInclusion
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.centerInclusion_injective
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.originalCenterPoints
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.originalCenterPoints_value
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.originalCenterSource
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.originalQuotientCoordinate
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.original_weights_projection
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.original_quotient_evaluation_covariance
feit_report_type Feit.E8A4OriginalCenterCoordinatesR50.original_center_card
feit_report_type Feit.E8A4OriginalTurnCoordinatesR50.five_smul_mem_rootPair
feit_report_type Feit.E8A4OriginalTurnCoordinatesR50.five_smul_injective
feit_report_type Feit.E8A4OriginalTurnCoordinatesR50.weight_hom_ext
feit_report_type Feit.E8A4OriginalTurnCoordinatesR50.original_word_representative
feit_report_type Feit.E8A4OriginalTurnCoordinatesR50.original_turn_representative
feit_report_type Feit.E8A4OriginalTurnCoordinatesR50.original_normalized_turn
feit_report_type Feit.E8A4OriginalRepresentativesR50.original_coordinate_form
feit_report_type Feit.E8A4OriginalRepresentativesR50.original_simple_representatives
feit_report_type Feit.E8A4OriginalRepresentativesR50.original_turn_in_weyl
feit_report_type Feit.E8A4OriginalRepresentativesR50.original_every_representative_normalizes
feit_report_type Feit.E8A4OriginalRepresentativesR50.intersectionAction
feit_report_type Feit.E8A4OriginalRepresentativesR50.original_every_representative_generates
feit_report_type Feit.E8A4OriginalRepresentativesR50.original_normalizer_cyclic_four
feit_report_type Feit.E8A4OriginalConclusionR50.naturalCenterPoints
feit_report_type Feit.E8A4OriginalConclusionR50.naturalCenterPoints_value
feit_report_type Feit.E8A4OriginalConclusionR50.natural_center_kernel
feit_report_type Feit.E8A4OriginalConclusionR50.naturalCenterAction
feit_report_type Feit.E8A4OriginalConclusionR50.naturalCenterAction_value
feit_report_type Feit.E8A4OriginalConclusionR50.original_natural_center_action_faithful
feit_report_type Feit.E8A4OriginalConclusionR50.original_a4_normalizer
#print Feit.E8A4OriginalRepresentativesR50.original_every_representative_generates
#print Feit.E8A4OriginalConclusionR50.original_a4_normalizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4OriginalCenterCoordinatesR50, `Feit.E8A4OriginalTurnCoordinatesR50, `Feit.E8A4OriginalRepresentativesR50, `Feit.E8A4OriginalConclusionR50] do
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
