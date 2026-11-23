import Feit.AxiomGate
import Feit.B3LinearOriginalGlobalUpperR48
import Feit.B3LinearOriginalUpperSourceR48
import Feit.B3LinearOriginalSixUppersR48
import Feit.B3LinearOriginalQuadraticOrdinaryR48
import Feit.B3LinearOriginalRationalSignMatchedR48
import Feit.B3LinearOriginalSignActionsR48
import Feit.B3LinearOriginalQuadraticSignMatchedR48
import Feit.B3LinearOriginalRationalSignFullR48

/-! New original upper and matched-sign cohort only. All eight mathematical
modules must actually pass before admission. Six-family assignment to these
same source dictionaries remains explicit; no whole B3 promotion from this
audit. Direct controls are limited syntactic tests; 20k type reports can elide. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.B3LinearOriginalGlobalUpperR48.exists_original_global_upper, `Feit.B3LinearOriginalUpperSourceR48.RawUpperSource.exists_upper, `Feit.B3LinearOriginalUpperSourceR48.exists_upper_from_shape, `Feit.B3LinearOriginalSixUppersR48.coefficientField, `Feit.B3LinearOriginalSixUppersR48.original_six_upper_extensions, `Feit.B3LinearOriginalQuadraticOrdinaryR48.original_ordinary_upper_full_stabilizer, `Feit.B3LinearOriginalRationalSignMatchedR48.signCharacter, `Feit.B3LinearOriginalRationalSignMatchedR48.signCharacter_value, `Feit.B3LinearOriginalRationalSignMatchedR48.original_rational_sign_matched, `Feit.B3LinearOriginalSignActionsR48.original_sign_actions, `Feit.B3LinearOriginalSignActionsR48.original_inflated_sign_actions, `Feit.B3LinearOriginalSignActionsR48.original_inflated_full_stabilizer, `Feit.B3LinearOriginalQuadraticSignMatchedR48.originalProjection, `Feit.B3LinearOriginalQuadraticSignMatchedR48.originalProjection_surjective, `Feit.B3LinearOriginalQuadraticSignMatchedR48.original_quadratic_sign_matched, `Feit.B3LinearOriginalRationalSignFullR48.original_rational_sign_full_stabilizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3LinearOriginalGlobalUpperR48
feit_assert_module_axioms Feit.B3LinearOriginalUpperSourceR48
feit_assert_module_axioms Feit.B3LinearOriginalSixUppersR48
feit_assert_module_axioms Feit.B3LinearOriginalQuadraticOrdinaryR48
feit_assert_module_axioms Feit.B3LinearOriginalRationalSignMatchedR48
feit_assert_module_axioms Feit.B3LinearOriginalSignActionsR48
feit_assert_module_axioms Feit.B3LinearOriginalQuadraticSignMatchedR48
feit_assert_module_axioms Feit.B3LinearOriginalRationalSignFullR48

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalGlobalUpperR48.exists_original_global_upper
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalUpperSourceR48.RawUpperSource.exists_upper
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalUpperSourceR48.exists_upper_from_shape
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixUppersR48.original_six_upper_extensions
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalQuadraticOrdinaryR48.original_ordinary_upper_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRationalSignMatchedR48.signCharacter_value
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRationalSignMatchedR48.original_rational_sign_matched
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignActionsR48.original_sign_actions
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignActionsR48.original_inflated_sign_actions
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSignActionsR48.original_inflated_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalQuadraticSignMatchedR48.originalProjection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalQuadraticSignMatchedR48.original_quadratic_sign_matched
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRationalSignFullR48.original_rational_sign_full_stabilizer

feit_report_type Feit.B3LinearOriginalGlobalUpperR48.exists_original_global_upper
feit_report_type Feit.B3LinearOriginalUpperSourceR48.exists_upper_from_shape
feit_report_type Feit.B3LinearOriginalSixUppersR48.original_six_upper_extensions
feit_report_type Feit.B3LinearOriginalQuadraticOrdinaryR48.original_ordinary_upper_full_stabilizer
feit_report_type Feit.B3LinearOriginalRationalSignMatchedR48.original_rational_sign_matched
feit_report_type Feit.B3LinearOriginalSignActionsR48.original_inflated_full_stabilizer
feit_report_type Feit.B3LinearOriginalQuadraticSignMatchedR48.original_quadratic_sign_matched
feit_report_type Feit.B3LinearOriginalRationalSignFullR48.original_rational_sign_full_stabilizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearOriginalGlobalUpperR48, `Feit.B3LinearOriginalUpperSourceR48, `Feit.B3LinearOriginalSixUppersR48, `Feit.B3LinearOriginalQuadraticOrdinaryR48, `Feit.B3LinearOriginalRationalSignMatchedR48, `Feit.B3LinearOriginalSignActionsR48, `Feit.B3LinearOriginalQuadraticSignMatchedR48, `Feit.B3LinearOriginalRationalSignFullR48] do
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
