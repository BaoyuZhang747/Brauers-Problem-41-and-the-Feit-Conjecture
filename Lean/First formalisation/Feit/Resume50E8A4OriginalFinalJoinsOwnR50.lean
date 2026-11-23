import Feit.AxiomGate
import Feit.E8A4OriginalNormalizerOrientationR50
import Feit.E8A4OriginalCenterActionR50

/-! New-only joins for both original glue orientations and the same geometric
normalizer action on the centre. Original lattice/root/evaluation source
application remains separate; no earlier module audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8A4OriginalNormalizerOrientationR50.original_positive_generator,
      `Feit.E8A4OriginalNormalizerOrientationR50.original_both_orientations,
      `Feit.E8A4OriginalCenterActionR50.original_lattice_quotient_card,
      `Feit.E8A4OriginalCenterActionR50.original_center_order,
      `Feit.E8A4OriginalCenterActionR50.originalWeights,
      `Feit.E8A4OriginalCenterActionR50.original_weights_kernel,
      `Feit.E8A4OriginalCenterActionR50.original_points_kernel,
      `Feit.E8A4OriginalCenterActionR50.originalIntersectionCenterAction,
      `Feit.E8A4OriginalCenterActionR50.original_intersection_center_action_injective,
      `Feit.E8A4OriginalCenterActionR50.originalNormalizerCenterAction,
      `Feit.E8A4OriginalCenterActionR50.original_normalizer_center_action_injective,
      `Feit.E8A4OriginalCenterActionR50.original_normalizer_center_action_value] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4OriginalNormalizerOrientationR50
feit_assert_module_axioms Feit.E8A4OriginalCenterActionR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerOrientationR50.original_positive_generator
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerOrientationR50.original_both_orientations
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterActionR50.original_lattice_quotient_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterActionR50.original_center_order
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterActionR50.original_weights_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterActionR50.original_points_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterActionR50.original_intersection_center_action_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterActionR50.original_normalizer_center_action_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterActionR50.original_normalizer_center_action_value
feit_report_type Feit.E8A4OriginalNormalizerOrientationR50.original_positive_generator
feit_report_type Feit.E8A4OriginalNormalizerOrientationR50.original_both_orientations
feit_report_type Feit.E8A4OriginalCenterActionR50.original_lattice_quotient_card
feit_report_type Feit.E8A4OriginalCenterActionR50.original_center_order
feit_report_type Feit.E8A4OriginalCenterActionR50.originalWeights
feit_report_type Feit.E8A4OriginalCenterActionR50.original_weights_kernel
feit_report_type Feit.E8A4OriginalCenterActionR50.original_points_kernel
feit_report_type Feit.E8A4OriginalCenterActionR50.originalIntersectionCenterAction
feit_report_type Feit.E8A4OriginalCenterActionR50.original_intersection_center_action_injective
feit_report_type Feit.E8A4OriginalCenterActionR50.originalNormalizerCenterAction
feit_report_type Feit.E8A4OriginalCenterActionR50.original_normalizer_center_action_injective
feit_report_type Feit.E8A4OriginalCenterActionR50.original_normalizer_center_action_value
#print Feit.E8A4OriginalNormalizerOrientationR50.original_both_orientations
#print Feit.E8A4OriginalCenterActionR50.original_points_kernel

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4OriginalNormalizerOrientationR50, `Feit.E8A4OriginalCenterActionR50] do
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
