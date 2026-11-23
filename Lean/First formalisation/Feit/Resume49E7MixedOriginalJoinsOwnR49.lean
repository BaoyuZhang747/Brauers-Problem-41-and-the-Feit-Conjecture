import Feit.AxiomGate
import Feit.E7MixedOriginalCyclicQuotientR49
import Feit.E7MixedOriginalNormalGeneratorsR49
import Feit.E7MixedOriginalCommonModelR49
import Feit.E7MixedOriginalAmbientCoordinatesR49
import Feit.E7MixedOriginalLowerCharacterR49
import Feit.E7MixedOriginalNormalCoefficientFieldR49

/-! New-only audit of original quotient, ambient coordinates, same cocycle,
normal generators and lower ordinary character/field connections.
Six new modules; original source instantiation and final assembly remain explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalCyclicQuotientR49.quotient_generated,
      `Feit.E7MixedOriginalCyclicQuotientR49.original_quotient_order,
      `Feit.E7MixedOriginalCyclicQuotientR49.original_power_element,
      `Feit.E7MixedOriginalNormalGeneratorsR49.original_normal_words,
      `Feit.E7MixedOriginalNormalGeneratorsR49.original_normal_generated,
      `Feit.E7MixedOriginalCommonModelR49.lowerModel,
      `Feit.E7MixedOriginalCommonModelR49.lowerModel_mk,
      `Feit.E7MixedOriginalCommonModelR49.original_cocycle_restriction,
      `Feit.E7MixedOriginalCommonModelR49.original_lower_factor_on_common_quotient,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.field_generator_spans,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.cyclicEquiv,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.cyclicEquiv_generator,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.action,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.action_generator,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.ambientEquiv,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_left,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_right,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_inl,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_generator,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.original_normal_transport,
      `Feit.E7MixedOriginalAmbientCoordinatesR49.original_corrected_element_coordinates,
      `Feit.E7MixedOriginalLowerCharacterR49.intersectionMap,
      `Feit.E7MixedOriginalLowerCharacterR49.intersectionMap_surjective,
      `Feit.E7MixedOriginalLowerCharacterR49.exists_original_lower_character,
      `Feit.E7MixedOriginalNormalCoefficientFieldR49.original_coefficient_normal_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalCyclicQuotientR49
feit_assert_module_axioms Feit.E7MixedOriginalNormalGeneratorsR49
feit_assert_module_axioms Feit.E7MixedOriginalCommonModelR49
feit_assert_module_axioms Feit.E7MixedOriginalAmbientCoordinatesR49
feit_assert_module_axioms Feit.E7MixedOriginalLowerCharacterR49
feit_assert_module_axioms Feit.E7MixedOriginalNormalCoefficientFieldR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCyclicQuotientR49.quotient_generated
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCyclicQuotientR49.original_quotient_order
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCyclicQuotientR49.original_power_element
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalGeneratorsR49.original_normal_words
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalGeneratorsR49.original_normal_generated
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCommonModelR49.lowerModel_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCommonModelR49.original_cocycle_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCommonModelR49.original_lower_factor_on_common_quotient
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalAmbientCoordinatesR49.field_generator_spans
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalAmbientCoordinatesR49.cyclicEquiv_generator
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalAmbientCoordinatesR49.action_generator
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_left
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_right
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_inl
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalAmbientCoordinatesR49.ambientEquiv_generator
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalAmbientCoordinatesR49.original_normal_transport
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalAmbientCoordinatesR49.original_corrected_element_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLowerCharacterR49.intersectionMap_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLowerCharacterR49.exists_original_lower_character
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalCoefficientFieldR49.original_coefficient_normal_field
feit_report_type Feit.E7MixedOriginalCyclicQuotientR49.original_power_element
feit_report_type Feit.E7MixedOriginalNormalGeneratorsR49.original_normal_generated
feit_report_type Feit.E7MixedOriginalCommonModelR49.original_lower_factor_on_common_quotient
feit_report_type Feit.E7MixedOriginalAmbientCoordinatesR49.original_corrected_element_coordinates
feit_report_type Feit.E7MixedOriginalLowerCharacterR49.exists_original_lower_character
feit_report_type Feit.E7MixedOriginalNormalCoefficientFieldR49.original_coefficient_normal_field

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalCyclicQuotientR49, `Feit.E7MixedOriginalNormalGeneratorsR49, `Feit.E7MixedOriginalCommonModelR49, `Feit.E7MixedOriginalAmbientCoordinatesR49, `Feit.E7MixedOriginalLowerCharacterR49, `Feit.E7MixedOriginalNormalCoefficientFieldR49] do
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
