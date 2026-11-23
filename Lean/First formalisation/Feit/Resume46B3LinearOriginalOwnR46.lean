import Feit.AxiomGate
import Feit.B3LinearOriginalHLBridgeR46
import Feit.B3LinearAbsoluteRangesR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Seven new B3 linear modules only; twenty-two proposition controls,
five qualified reports and module inventories. Whole-six-character and
original source applicability remain separate; no old audit replay. -/

run_cmd do
  for declaration in #[`Feit.B3LinearA2FullTwistR46.exponent_sum, `Feit.B3LinearA2FullTwistR46.full_twist_product, `Feit.B3LinearA2FullTwistR46.full_twist_scalar, `Feit.B3LinearA2FullTwistR46.original_component_square, `Feit.B3LinearCrossedOperatorsR46.corrected_commutes_left, `Feit.B3LinearCrossedOperatorsR46.corrected_commutes_right, `Feit.B3LinearCrossedOperatorsR46.original_corrected_square, `Feit.B3LinearSignProjectorsR46.sign_sum, `Feit.B3LinearSignProjectorsR46.sign_orthogonal, `Feit.B3LinearSignProjectorsR46.originalProjector_primitive, `Feit.B3LinearSignProjectorsR46.originalProjector_compress, `Feit.B3LinearOriginalProjectorR46.corrected_commutes_matrix, `Feit.B3LinearOriginalProjectorR46.normalized_independent, `Feit.B3LinearOriginalProjectorR46.original_projector_primitive, `Feit.B3LinearOriginalFieldRangesR46.original_commutant_fixed, `Feit.B3LinearOriginalFieldRangesR46.original_range_extension_irreducible, `Feit.B3LinearOriginalHLBridgeR46.normalized_J_square, `Feit.B3LinearOriginalHLBridgeR46.corrected_span, `Feit.B3LinearOriginalHLBridgeR46.corrected_independent, `Feit.B3LinearOriginalHLBridgeR46.hook_parameter_square, `Feit.B3LinearAbsoluteRangesR46.literal_range_scalar, `Feit.B3LinearAbsoluteRangesR46.original_range_absolutely_irreducible] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3LinearA2FullTwistR46
feit_assert_module_axioms Feit.B3LinearCrossedOperatorsR46
feit_assert_module_axioms Feit.B3LinearSignProjectorsR46
feit_assert_module_axioms Feit.B3LinearOriginalProjectorR46
feit_assert_module_axioms Feit.B3LinearOriginalFieldRangesR46
feit_assert_module_axioms Feit.B3LinearOriginalHLBridgeR46
feit_assert_module_axioms Feit.B3LinearAbsoluteRangesR46

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearA2FullTwistR46.exponent_sum
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearA2FullTwistR46.full_twist_product
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearA2FullTwistR46.full_twist_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearA2FullTwistR46.original_component_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearCrossedOperatorsR46.corrected_commutes_left
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearCrossedOperatorsR46.corrected_commutes_right
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearCrossedOperatorsR46.original_corrected_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearSignProjectorsR46.sign_sum
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearSignProjectorsR46.sign_orthogonal
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearSignProjectorsR46.originalProjector_primitive
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearSignProjectorsR46.originalProjector_compress
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalProjectorR46.corrected_commutes_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalProjectorR46.normalized_independent
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalProjectorR46.original_projector_primitive
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalFieldRangesR46.original_commutant_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalFieldRangesR46.original_range_extension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalHLBridgeR46.normalized_J_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalHLBridgeR46.corrected_span
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalHLBridgeR46.corrected_independent
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalHLBridgeR46.hook_parameter_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearAbsoluteRangesR46.literal_range_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearAbsoluteRangesR46.original_range_absolutely_irreducible

feit_report_type Feit.B3LinearA2FullTwistR46.original_component_square
feit_report_type Feit.B3LinearCrossedOperatorsR46.original_corrected_square
feit_report_type Feit.B3LinearOriginalProjectorR46.original_projector_primitive
feit_report_type Feit.B3LinearOriginalFieldRangesR46.original_range_extension_irreducible
feit_report_type Feit.B3LinearAbsoluteRangesR46.original_range_absolutely_irreducible

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearA2FullTwistR46, `Feit.B3LinearCrossedOperatorsR46, `Feit.B3LinearSignProjectorsR46, `Feit.B3LinearOriginalProjectorR46, `Feit.B3LinearOriginalFieldRangesR46, `Feit.B3LinearOriginalHLBridgeR46, `Feit.B3LinearAbsoluteRangesR46] do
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
