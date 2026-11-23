import Feit.AxiomGate
import Feit.B3LinearOriginalSixFieldCasesR48
import Feit.B3LinearOriginalRationalSignFieldZeroR49
import Feit.B3LinearOriginalQuadraticSignFieldR49
import Feit.B3LinearOriginalSixMatchedR49
import Feit.B3LinearOriginalJordanMatchedR49

/-! New same-six/Jordan-to-Spin source assembly only. Nine selected values,
eight limited direct controls, five gates/inventories and qualified20k type
reports. All five mathematical parents must pass first. Original source
applicability, exact hook field equality and q=3 faithful branch remain
separate from this q=1 original conclusion; no old audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3LinearOriginalSixFieldCasesR48.nonhook_field, `Feit.B3LinearOriginalSixFieldCasesR48.square_root_field, `Feit.B3LinearOriginalSixFieldCasesR48.even_power_fields, `Feit.B3LinearOriginalSixFieldCasesR48.nonrational_requires_odd_hook, `Feit.B3LinearOriginalRationalSignFieldZeroR49.original_rational_sign_from_field_zero, `Feit.B3LinearOriginalQuadraticSignFieldR49.original_quadratic_sign_from_field, `Feit.B3LinearOriginalSixMatchedR49.originalSpinCharacter, `Feit.B3LinearOriginalSixMatchedR49.original_six_matched, `Feit.B3LinearOriginalJordanMatchedR49.original_spin_jordan_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3LinearOriginalSixFieldCasesR48
feit_assert_module_axioms Feit.B3LinearOriginalRationalSignFieldZeroR49
feit_assert_module_axioms Feit.B3LinearOriginalQuadraticSignFieldR49
feit_assert_module_axioms Feit.B3LinearOriginalSixMatchedR49
feit_assert_module_axioms Feit.B3LinearOriginalJordanMatchedR49

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixFieldCasesR48.nonhook_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixFieldCasesR48.square_root_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixFieldCasesR48.even_power_fields
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixFieldCasesR48.nonrational_requires_odd_hook
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRationalSignFieldZeroR49.original_rational_sign_from_field_zero
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalQuadraticSignFieldR49.original_quadratic_sign_from_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixMatchedR49.original_six_matched
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalJordanMatchedR49.original_spin_jordan_matched

feit_report_type Feit.B3LinearOriginalSixFieldCasesR48.nonrational_requires_odd_hook
feit_report_type Feit.B3LinearOriginalRationalSignFieldZeroR49.original_rational_sign_from_field_zero
feit_report_type Feit.B3LinearOriginalQuadraticSignFieldR49.original_quadratic_sign_from_field
feit_report_type Feit.B3LinearOriginalSixMatchedR49.original_six_matched
feit_report_type Feit.B3LinearOriginalJordanMatchedR49.original_spin_jordan_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearOriginalSixFieldCasesR48, `Feit.B3LinearOriginalRationalSignFieldZeroR49, `Feit.B3LinearOriginalQuadraticSignFieldR49, `Feit.B3LinearOriginalSixMatchedR49, `Feit.B3LinearOriginalJordanMatchedR49] do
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
