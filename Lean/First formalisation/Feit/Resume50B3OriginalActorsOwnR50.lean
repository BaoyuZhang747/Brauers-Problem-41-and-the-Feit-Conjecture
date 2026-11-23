import Feit.AxiomGate
import Feit.B3LinearOriginalDiagonalAveragesR50
import Feit.B3LinearOriginalSelectedDiagonalR50
import Feit.B3OriginalNormalizerCommutantR50
import Feit.B3LinearOriginalHLNormalizationR50
import Feit.B3LinearOriginalActorProducerR50

/-! New-only original diagonal and HL source deductions. 24 selected values,
18 limited direct controls, five module gates/inventories/type reports.
Definitions receive structural checks only. Type printing is bounded at20k and
may elide terms. All five exact parents must be actual before admission;
original source applicability and whole B3 conclusion remain separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3LinearOriginalDiagonalAveragesR50.original_line_fixed, `Feit.B3LinearOriginalDiagonalAveragesR50.diagonalEquiv, `Feit.B3LinearOriginalDiagonalAveragesR50.diagonalUnit, `Feit.B3LinearOriginalDiagonalAveragesR50.diagonal_raw_value, `Feit.B3LinearOriginalDiagonalAveragesR50.diagonal_right, `Feit.B3LinearOriginalDiagonalAveragesR50.diagonal_covariance, `Feit.B3LinearOriginalDiagonalAveragesR50.original_average_response, `Feit.B3LinearOriginalDiagonalAveragesR50.original_average_conjugation, `Feit.B3LinearOriginalSelectedDiagonalR50.original_shape_commutes, `Feit.B3LinearOriginalSelectedDiagonalR50.selectedDiagonal, `Feit.B3LinearOriginalSelectedDiagonalR50.selected_value, `Feit.B3LinearOriginalSelectedDiagonalR50.selected_covariance, `Feit.B3LinearOriginalSelectedDiagonalR50.selected_operator_response, `Feit.B3LinearOriginalSelectedDiagonalR50.selected_operator_conjugation, `Feit.B3OriginalNormalizerCommutantR50.pullbackForget, `Feit.B3OriginalNormalizerCommutantR50.pullbackForget_apply, `Feit.B3OriginalNormalizerCommutantR50.normalizerEquiv, `Feit.B3OriginalNormalizerCommutantR50.normalizerEquiv_apply, `Feit.B3OriginalNormalizerCommutantR50.normalizerEquiv_toLinearMap, `Feit.B3LinearOriginalHLNormalizationR50.complement_square_coefficient, `Feit.B3LinearOriginalHLNormalizationR50.complement_cross_coefficient, `Feit.B3LinearOriginalHLNormalizationR50.original_J_square, `Feit.B3LinearOriginalHLNormalizationR50.original_J_interchanges, `Feit.B3LinearOriginalActorProducerR50.originalActorSource] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3LinearOriginalDiagonalAveragesR50
feit_assert_module_axioms Feit.B3LinearOriginalSelectedDiagonalR50
feit_assert_module_axioms Feit.B3OriginalNormalizerCommutantR50
feit_assert_module_axioms Feit.B3LinearOriginalHLNormalizationR50
feit_assert_module_axioms Feit.B3LinearOriginalActorProducerR50

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalDiagonalAveragesR50.original_line_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalDiagonalAveragesR50.diagonal_raw_value
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalDiagonalAveragesR50.diagonal_right
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalDiagonalAveragesR50.diagonal_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalDiagonalAveragesR50.original_average_response
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalDiagonalAveragesR50.original_average_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedDiagonalR50.original_shape_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedDiagonalR50.selected_value
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedDiagonalR50.selected_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedDiagonalR50.selected_operator_response
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSelectedDiagonalR50.selected_operator_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalNormalizerCommutantR50.pullbackForget_apply
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalNormalizerCommutantR50.normalizerEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalNormalizerCommutantR50.normalizerEquiv_toLinearMap
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalHLNormalizationR50.complement_square_coefficient
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalHLNormalizationR50.complement_cross_coefficient
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalHLNormalizationR50.original_J_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalHLNormalizationR50.original_J_interchanges

feit_report_type Feit.B3LinearOriginalDiagonalAveragesR50.original_average_conjugation
feit_report_type Feit.B3LinearOriginalSelectedDiagonalR50.selected_operator_conjugation
feit_report_type Feit.B3OriginalNormalizerCommutantR50.normalizerEquiv_toLinearMap
feit_report_type Feit.B3LinearOriginalHLNormalizationR50.original_J_square
feit_report_type Feit.B3LinearOriginalActorProducerR50.originalActorSource

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearOriginalDiagonalAveragesR50, `Feit.B3LinearOriginalSelectedDiagonalR50, `Feit.B3OriginalNormalizerCommutantR50, `Feit.B3LinearOriginalHLNormalizationR50, `Feit.B3LinearOriginalActorProducerR50] do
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
