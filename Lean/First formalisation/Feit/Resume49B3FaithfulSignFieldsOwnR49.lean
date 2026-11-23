import Feit.AxiomGate
import Feit.B3FaithfulOriginalSourceR49
import Feit.B3LinearOriginalSignFieldExactR49
import Feit.B3LinearOriginalSignFieldBoundsR49

/-! New original faithful source packaging and exact original sign fields.
Eight selected values, seven limited direct controls, three module gates and
inventories. Three qualified20k type reports. All actual parents required;
source applicability and original field/series identifications stay separate.
The signedScalar definition is structural only; no prior cohort replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3FaithfulOriginalSourceR49.original_faithful_matched, `Feit.B3LinearOriginalSignFieldExactR49.signedScalar, `Feit.B3LinearOriginalSignFieldExactR49.signedScalar_ne_zero, `Feit.B3LinearOriginalSignFieldExactR49.normalized_signed, `Feit.B3LinearOriginalSignFieldExactR49.original_sign_field_exact, `Feit.B3LinearOriginalSignFieldBoundsR49.original_sign_field_le, `Feit.B3LinearOriginalSignFieldBoundsR49.original_sign_field_rational, `Feit.B3LinearOriginalSignFieldBoundsR49.original_inflated_sign_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3FaithfulOriginalSourceR49
feit_assert_module_axioms Feit.B3LinearOriginalSignFieldExactR49
feit_assert_module_axioms Feit.B3LinearOriginalSignFieldBoundsR49

feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulOriginalSourceR49.original_faithful_matched
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignFieldExactR49.signedScalar_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignFieldExactR49.normalized_signed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignFieldExactR49.original_sign_field_exact
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignFieldBoundsR49.original_sign_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignFieldBoundsR49.original_sign_field_rational
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignFieldBoundsR49.original_inflated_sign_field

feit_report_type Feit.B3FaithfulOriginalSourceR49.original_faithful_matched
feit_report_type Feit.B3LinearOriginalSignFieldExactR49.original_sign_field_exact
feit_report_type Feit.B3LinearOriginalSignFieldBoundsR49.original_sign_field_rational

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3FaithfulOriginalSourceR49, `Feit.B3LinearOriginalSignFieldExactR49, `Feit.B3LinearOriginalSignFieldBoundsR49] do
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
