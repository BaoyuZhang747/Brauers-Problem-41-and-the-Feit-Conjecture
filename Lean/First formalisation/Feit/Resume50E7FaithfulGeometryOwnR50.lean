import Feit.AxiomGate
import Feit.E7FaithfulOriginalAmbientCopiesR50
import Feit.E7OrderSixOriginalScalarLineR50
import Feit.E7FaithfulOriginalScalarCentralizerR50
import Feit.E7FaithfulOriginalProjectiveAmbientR50
import Feit.E7FaithfulOriginalCentralGeometryR50
import Feit.E7OrderSixOriginalFaithfulGeometryR50

/-! First focused six-module faithful geometry, original copies and scalar-line audit. No replay of the
earlier torus/ambient audits. The direct controls are limited;
same original group and published-input applicability need separate review. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7FaithfulOriginalAmbientCopiesR50.original_field_square,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.normalCopy,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.normalCopy_normal,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.normalEquiv,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.original_normal_copy,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.ambientMap,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.ambientMap_injective,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.fieldCopy,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.fieldEquiv,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.original_field_normal,
      `Feit.E7FaithfulOriginalAmbientCopiesR50.original_field_generator,
      `Feit.E7OrderSixOriginalScalarLineR50.lambda,
      `Feit.E7OrderSixOriginalScalarLineR50.original_lambda_period,
      `Feit.E7OrderSixOriginalScalarLineR50.original_lambda_fixed,
      `Feit.E7OrderSixOriginalScalarLineR50.original_parent_scalar,
      `Feit.E7FaithfulOriginalScalarCentralizerR50.original_centralizer_le_kernel,
      `Feit.E7FaithfulOriginalScalarCentralizerR50.original_centralizer,
      `Feit.E7FaithfulOriginalScalarCentralizerR50.scalarEquiv,
      `Feit.E7FaithfulOriginalScalarCentralizerR50.scalarEquiv_val,
      `Feit.E7FaithfulOriginalScalarCentralizerR50.scalar,
      `Feit.E7FaithfulOriginalScalarCentralizerR50.original_scalar,
      `Feit.E7FaithfulOriginalScalarCentralizerR50.centralRegular,
      `Feit.E7FaithfulOriginalScalarCentralizerR50.original_central_in,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.fieldEquiv,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.fieldEquiv_generator,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.projection,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_inl,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_generator,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_surjective,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_kernel,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_scalar_kernel,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_normal_image,
      `Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_original_image,
      `Feit.E7FaithfulOriginalCentralGeometryR50.scalarH,
      `Feit.E7FaithfulOriginalCentralGeometryR50.ambientScalar,
      `Feit.E7FaithfulOriginalCentralGeometryR50.original_projective_image,
      `Feit.E7FaithfulOriginalCentralGeometryR50.original_scalar_commute,
      `Feit.E7FaithfulOriginalCentralGeometryR50.ambientScalar_injective,
      `Feit.E7FaithfulOriginalCentralGeometryR50.original_projective_action_faithful,
      `Feit.E7FaithfulOriginalCentralGeometryR50.original_centralizer,
      `Feit.E7FaithfulOriginalCentralGeometryR50.scalarEquiv,
      `Feit.E7FaithfulOriginalCentralGeometryR50.scalar,
      `Feit.E7FaithfulOriginalCentralGeometryR50.centralRegular,
      `Feit.E7FaithfulOriginalCentralGeometryR50.centralRegular_apply,
      `Feit.E7FaithfulOriginalCentralGeometryR50.original_scalar,
      `Feit.E7FaithfulOriginalCentralGeometryR50.original_central_in,
      `Feit.E7OrderSixOriginalFaithfulGeometryR50.original_faithful_nine_from_original_geometry ] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7FaithfulOriginalAmbientCopiesR50
feit_assert_module_axioms Feit.E7OrderSixOriginalScalarLineR50
feit_assert_module_axioms Feit.E7FaithfulOriginalScalarCentralizerR50
feit_assert_module_axioms Feit.E7FaithfulOriginalProjectiveAmbientR50
feit_assert_module_axioms Feit.E7FaithfulOriginalCentralGeometryR50
feit_assert_module_axioms Feit.E7OrderSixOriginalFaithfulGeometryR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalAmbientCopiesR50.normalCopy_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalAmbientCopiesR50.ambientMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalAmbientCopiesR50.original_field_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalAmbientCopiesR50.original_field_generator
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalScalarLineR50.original_lambda_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalScalarLineR50.original_lambda_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalScalarLineR50.original_parent_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalScalarCentralizerR50.original_centralizer_le_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalScalarCentralizerR50.original_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_original_image
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalCentralGeometryR50.original_projective_image
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalCentralGeometryR50.original_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalCentralGeometryR50.original_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalCentralGeometryR50.original_central_in
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFaithfulGeometryR50.original_faithful_nine_from_original_geometry
feit_report_type Feit.E7FaithfulOriginalAmbientCopiesR50.normalCopy_normal
feit_report_type Feit.E7FaithfulOriginalAmbientCopiesR50.ambientMap_injective
feit_report_type Feit.E7FaithfulOriginalAmbientCopiesR50.original_field_normal
feit_report_type Feit.E7FaithfulOriginalAmbientCopiesR50.original_field_generator
feit_report_type Feit.E7OrderSixOriginalScalarLineR50.original_lambda_period
feit_report_type Feit.E7OrderSixOriginalScalarLineR50.original_lambda_fixed
feit_report_type Feit.E7OrderSixOriginalScalarLineR50.original_parent_scalar
feit_report_type Feit.E7FaithfulOriginalScalarCentralizerR50.original_centralizer_le_kernel
feit_report_type Feit.E7FaithfulOriginalScalarCentralizerR50.original_centralizer
feit_report_type Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_surjective
feit_report_type Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_kernel
feit_report_type Feit.E7FaithfulOriginalProjectiveAmbientR50.projection_original_image
feit_report_type Feit.E7FaithfulOriginalCentralGeometryR50.original_projective_image
feit_report_type Feit.E7FaithfulOriginalCentralGeometryR50.original_centralizer
feit_report_type Feit.E7FaithfulOriginalCentralGeometryR50.original_scalar
feit_report_type Feit.E7FaithfulOriginalCentralGeometryR50.original_central_in
feit_report_type Feit.E7OrderSixOriginalFaithfulGeometryR50.original_faithful_nine_from_original_geometry

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7FaithfulOriginalAmbientCopiesR50,`Feit.E7OrderSixOriginalScalarLineR50,`Feit.E7FaithfulOriginalScalarCentralizerR50,`Feit.E7FaithfulOriginalProjectiveAmbientR50,`Feit.E7FaithfulOriginalCentralGeometryR50,`Feit.E7OrderSixOriginalFaithfulGeometryR50] do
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
