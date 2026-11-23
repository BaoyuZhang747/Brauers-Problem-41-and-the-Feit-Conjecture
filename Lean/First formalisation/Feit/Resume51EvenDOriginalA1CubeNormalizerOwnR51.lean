import Feit.AxiomGate
import Feit.EvenDOriginalA1CubeNormalizerR51

/-! First new-only audit of the literal D4 A1^3 normalizer and line-action kernel certificate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDOriginalA1CubeNormalizerR51.alpha,
      `Feit.EvenDOriginalA1CubeNormalizerR51.subsystemRoot,
      `Feit.EvenDOriginalA1CubeNormalizerR51.b,
      `Feit.EvenDOriginalA1CubeNormalizerR51.simpleReflection,
      `Feit.EvenDOriginalA1CubeNormalizerR51.bReflection,
      `Feit.EvenDOriginalA1CubeNormalizerR51.parabolicWord,
      `Feit.EvenDOriginalA1CubeNormalizerR51.normalizerWord,
      `Feit.EvenDOriginalA1CubeNormalizerR51.preservesSubsystem,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_root_list,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_root_reflection_formula,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_reflection_coordinates,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_orthogonal_root_strings,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_parabolic_words,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_normalizer_line_certificate,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_normalizer_factorization_certificate,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_normalizer_words,
      `Feit.EvenDOriginalA1CubeNormalizerR51.normalizesParabolic,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_group_normalizer_certificate,
      `Feit.EvenDOriginalA1CubeNormalizerR51.original_kernel_words] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalA1CubeNormalizerR51
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_root_list
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_root_reflection_formula
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_reflection_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_orthogonal_root_strings
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_parabolic_words
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_normalizer_line_certificate
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_normalizer_factorization_certificate
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_normalizer_words
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_group_normalizer_certificate
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA1CubeNormalizerR51.original_kernel_words
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.alpha
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.subsystemRoot
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.b
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.simpleReflection
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.bReflection
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.parabolicWord
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.normalizerWord
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.preservesSubsystem
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_root_list
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_root_reflection_formula
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_reflection_coordinates
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_orthogonal_root_strings
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_parabolic_words
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_normalizer_line_certificate
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_normalizer_factorization_certificate
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_normalizer_words
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.normalizesParabolic
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_group_normalizer_certificate
feit_report_type Feit.EvenDOriginalA1CubeNormalizerR51.original_kernel_words
#print Feit.EvenDOriginalA1CubeNormalizerR51.original_kernel_words

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDOriginalA1CubeNormalizerR51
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
