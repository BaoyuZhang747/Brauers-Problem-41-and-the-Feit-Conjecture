import Feit.AxiomGate
import Feit.B3LinearDistinctSignRangesR46
import Feit.B3LinearDistinctCharactersR46
import Feit.B3LinearOriginalDiagonalR46
import Feit.B3LinearOriginalCharacterActionsR47
import Feit.B3LinearOriginalFullStabilizersR47
import Feit.B3LinearOriginalCoefficientActionR47
import Feit.B3LinearOriginalCoefficientFieldsR48
import Feit.B3LinearOriginalInducedResponseR48
import Feit.B3LinearOriginalCoefficientOperatorsR48

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

/-! Nine new B3 modules since the R46 linear audit only. No old audit replay.
Original model/source applicability, Jordan six and lower matching stay open.
Printed type elisions under the bounded20k setting are not full type inspection. -/

run_cmd do
  for declaration in #[`Feit.B3LinearDistinctSignRangesR46.original_sign_ranges_not_equivalent, `Feit.B3LinearDistinctCharactersR46.original_sign_characters_distinct, `Feit.B3LinearOriginalDiagonalR46.original_projector_exchange, `Feit.B3LinearOriginalCharacterActionsR47.literal_range_field_fixed, `Feit.B3LinearOriginalCharacterActionsR47.original_positive_character_not_diagonal_fixed, `Feit.B3LinearOriginalCharacterActionsR47.original_negative_character_not_diagonal_fixed, `Feit.B3LinearOriginalFullStabilizersR47.original_pair_full_stabilizers, `Feit.B3LinearOriginalCoefficientActionR47.original_projector_coefficient_exchange, `Feit.B3LinearOriginalCoefficientActionR47.original_character_coefficient_exchange, `Feit.B3LinearOriginalCoefficientActionR47.original_sign_field_not_rational, `Feit.B3LinearOriginalCoefficientActionR47.original_sign_field_exact, `Feit.B3LinearOriginalCoefficientFieldsR48.actual_sign_characters_distinct, `Feit.B3LinearOriginalCoefficientFieldsR48.original_model_field_le, `Feit.B3LinearOriginalCoefficientFieldsR48.original_rational_field_exact, `Feit.B3LinearOriginalCoefficientFieldsR48.original_quadratic_field_exact, `Feit.B3LinearOriginalInducedResponseR48.response, `Feit.B3LinearOriginalInducedResponseR48.response_right, `Feit.B3LinearOriginalInducedResponseR48.rational_average_fixed, `Feit.B3LinearOriginalCoefficientOperatorsR48.original_rational_matrix_unit_fixed, `Feit.B3LinearOriginalCoefficientOperatorsR48.original_corrected_fixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3LinearDistinctSignRangesR46
feit_assert_module_axioms Feit.B3LinearDistinctCharactersR46
feit_assert_module_axioms Feit.B3LinearOriginalDiagonalR46
feit_assert_module_axioms Feit.B3LinearOriginalCharacterActionsR47
feit_assert_module_axioms Feit.B3LinearOriginalFullStabilizersR47
feit_assert_module_axioms Feit.B3LinearOriginalCoefficientActionR47
feit_assert_module_axioms Feit.B3LinearOriginalCoefficientFieldsR48
feit_assert_module_axioms Feit.B3LinearOriginalInducedResponseR48
feit_assert_module_axioms Feit.B3LinearOriginalCoefficientOperatorsR48

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearDistinctSignRangesR46.original_sign_ranges_not_equivalent
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearDistinctCharactersR46.original_sign_characters_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalDiagonalR46.original_projector_exchange
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCharacterActionsR47.literal_range_field_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCharacterActionsR47.original_positive_character_not_diagonal_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCharacterActionsR47.original_negative_character_not_diagonal_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalFullStabilizersR47.original_pair_full_stabilizers
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientActionR47.original_projector_coefficient_exchange
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientActionR47.original_character_coefficient_exchange
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientActionR47.original_sign_field_not_rational
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientActionR47.original_sign_field_exact
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientFieldsR48.actual_sign_characters_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientFieldsR48.original_model_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientFieldsR48.original_rational_field_exact
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientFieldsR48.original_quadratic_field_exact
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalInducedResponseR48.response_right
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalInducedResponseR48.rational_average_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientOperatorsR48.original_rational_matrix_unit_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalCoefficientOperatorsR48.original_corrected_fixed
feit_report_type Feit.B3LinearOriginalFullStabilizersR47.original_pair_full_stabilizers
feit_report_type Feit.B3LinearOriginalCoefficientFieldsR48.original_quadratic_field_exact
feit_report_type Feit.B3LinearOriginalInducedResponseR48.rational_average_fixed
feit_report_type Feit.B3LinearOriginalCoefficientOperatorsR48.original_rational_matrix_unit_fixed

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearDistinctSignRangesR46, `Feit.B3LinearDistinctCharactersR46, `Feit.B3LinearOriginalDiagonalR46, `Feit.B3LinearOriginalCharacterActionsR47, `Feit.B3LinearOriginalFullStabilizersR47, `Feit.B3LinearOriginalCoefficientActionR47, `Feit.B3LinearOriginalCoefficientFieldsR48, `Feit.B3LinearOriginalInducedResponseR48, `Feit.B3LinearOriginalCoefficientOperatorsR48] do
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
