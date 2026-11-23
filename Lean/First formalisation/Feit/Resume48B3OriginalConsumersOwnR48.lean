import Feit.AxiomGate
import Feit.B3LinearOriginalSelectedResponseR48
import Feit.B3LinearOriginalSelectedFieldsR48
import Feit.B3LinearOriginalUpperModelR48
import Feit.B3LinearOriginalRationalMatchedR48
import Feit.B3LinearOriginalQuadraticMatchedR48
import Feit.B3LinearOriginalUpperFromHLR48

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

/-! Six new original B3 consumer modules only. No old audit replay.
Raw original coefficient-model/Jordan/full-Aut identifications remain explicit.
The legacy whole-induced one-factor caller is deliberately excluded;
the selected-response and selected-field consumers correct its applicability.
These limited syntactic controls do not establish source inhabitation or
whole manuscript coverage. Bounded printed type elisions are qualified. -/

run_cmd do
  for declaration in #[`Feit.B3LinearOriginalSelectedResponseR48.selectedResponse, `Feit.B3LinearOriginalSelectedResponseR48.selectedResponse_apply, `Feit.B3LinearOriginalSelectedResponseR48.selected_right, `Feit.B3LinearOriginalSelectedResponseR48.selected_operator_fixed, `Feit.B3LinearOriginalSelectedFieldsR48.original_selected_quadratic_field, `Feit.B3LinearOriginalUpperModelR48.complex_upper_restriction, `Feit.B3LinearOriginalUpperModelR48.complex_upper_irreducible, `Feit.B3LinearOriginalUpperModelR48.upper, `Feit.B3LinearOriginalUpperModelR48.upper_field_le, `Feit.B3LinearOriginalUpperModelR48.upper_restrict, `Feit.B3LinearOriginalRationalMatchedR48.lowerLine, `Feit.B3LinearOriginalRationalMatchedR48.lowerLine_base, `Feit.B3LinearOriginalRationalMatchedR48.lowerLine_actor, `Feit.B3LinearOriginalRationalMatchedR48.lowerLine_rational, `Feit.B3LinearOriginalRationalMatchedR48.original_rational_matched, `Feit.B3LinearOriginalQuadraticMatchedR48.original_quadratic_matched, `Feit.B3LinearOriginalUpperFromHLR48.exists_original_upper] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3LinearOriginalSelectedResponseR48
feit_assert_module_axioms Feit.B3LinearOriginalSelectedFieldsR48
feit_assert_module_axioms Feit.B3LinearOriginalUpperModelR48
feit_assert_module_axioms Feit.B3LinearOriginalRationalMatchedR48
feit_assert_module_axioms Feit.B3LinearOriginalQuadraticMatchedR48
feit_assert_module_axioms Feit.B3LinearOriginalUpperFromHLR48

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedResponseR48.selectedResponse_apply
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedResponseR48.selected_right
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedResponseR48.selected_operator_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedFieldsR48.original_selected_quadratic_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalUpperModelR48.complex_upper_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalUpperModelR48.complex_upper_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalUpperModelR48.upper_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalUpperModelR48.upper_restrict
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRationalMatchedR48.lowerLine_base
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRationalMatchedR48.lowerLine_actor
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRationalMatchedR48.lowerLine_rational
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRationalMatchedR48.original_rational_matched
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalQuadraticMatchedR48.original_quadratic_matched
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalUpperFromHLR48.exists_original_upper

feit_report_type Feit.B3LinearOriginalSelectedResponseR48.selected_operator_fixed
feit_report_type Feit.B3LinearOriginalSelectedFieldsR48.original_selected_quadratic_field
feit_report_type Feit.B3LinearOriginalUpperModelR48.upper_restrict
feit_report_type Feit.B3LinearOriginalRationalMatchedR48.original_rational_matched
feit_report_type Feit.B3LinearOriginalQuadraticMatchedR48.original_quadratic_matched
feit_report_type Feit.B3LinearOriginalUpperFromHLR48.exists_original_upper

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearOriginalSelectedResponseR48, `Feit.B3LinearOriginalSelectedFieldsR48, `Feit.B3LinearOriginalUpperModelR48, `Feit.B3LinearOriginalRationalMatchedR48, `Feit.B3LinearOriginalQuadraticMatchedR48, `Feit.B3LinearOriginalUpperFromHLR48] do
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
