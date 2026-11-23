import Feit.AxiomGate
import Feit.B3LinearOriginalQuadraticFullR48
import Feit.B3LinearOriginalFieldModelComparisonR48
import Feit.B3LinearOriginalSelectedModelFieldsR48
import Feit.B3LinearOriginalJordanSupportR48

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

/-! Four new B3 source-connection modules only. All four mathematical parents
actually passed before admission. Exact original operator dictionaries,
Jordan pairing source and six-character census remain separate obligations.
Direct-conclusion controls are limited syntactic checks; bounded printed
types can contain qualified elisions. No whole manuscript coverage claim. -/

run_cmd do
  for declaration in #[`Feit.B3LinearOriginalQuadraticFullR48.original_quadratic_full_stabilizer, `Feit.B3LinearOriginalFieldModelComparisonR48.fieldLine_complexification, `Feit.B3LinearOriginalFieldModelComparisonR48.originalComparison, `Feit.B3LinearOriginalFieldModelComparisonR48.selectedComparison, `Feit.B3LinearOriginalFieldModelComparisonR48.signComparison, `Feit.B3LinearOriginalFieldModelComparisonR48.original_model_character, `Feit.B3LinearOriginalSelectedModelFieldsR48.original_selected_model_quadratic_field, `Feit.B3LinearOriginalJordanSupportR48.original_ambient_expansion, `Feit.B3LinearOriginalJordanSupportR48.original_restriction_support, `Feit.B3LinearOriginalJordanSupportR48.original_induced_constituent] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3LinearOriginalQuadraticFullR48
feit_assert_module_axioms Feit.B3LinearOriginalFieldModelComparisonR48
feit_assert_module_axioms Feit.B3LinearOriginalSelectedModelFieldsR48
feit_assert_module_axioms Feit.B3LinearOriginalJordanSupportR48

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalQuadraticFullR48.original_quadratic_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalFieldModelComparisonR48.fieldLine_complexification
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalFieldModelComparisonR48.original_model_character
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedModelFieldsR48.original_selected_model_quadratic_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalJordanSupportR48.original_ambient_expansion
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalJordanSupportR48.original_restriction_support
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalJordanSupportR48.original_induced_constituent

feit_report_type Feit.B3LinearOriginalQuadraticFullR48.original_quadratic_full_stabilizer
feit_report_type Feit.B3LinearOriginalFieldModelComparisonR48.original_model_character
feit_report_type Feit.B3LinearOriginalSelectedModelFieldsR48.original_selected_model_quadratic_field
feit_report_type Feit.B3LinearOriginalJordanSupportR48.original_induced_constituent

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearOriginalQuadraticFullR48, `Feit.B3LinearOriginalFieldModelComparisonR48, `Feit.B3LinearOriginalSelectedModelFieldsR48, `Feit.B3LinearOriginalJordanSupportR48] do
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
