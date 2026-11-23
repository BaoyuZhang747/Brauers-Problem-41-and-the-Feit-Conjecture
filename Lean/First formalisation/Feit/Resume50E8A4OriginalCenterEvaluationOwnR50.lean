import Feit.AxiomGate
import Feit.E8A4OriginalCenterEvaluationR50

/-! New-only centre evaluation from the same torus and root kernel.
Original geometric evaluation/enough-roots applicability remains separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E8A4OriginalCenterEvaluationR50.Source,
      `Feit.E8A4OriginalCenterEvaluationR50.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_STRUCTURAL_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source/constructor type contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[
      `Feit.E8A4OriginalCenterEvaluationR50.Source.pointCharacter,
      `Feit.E8A4OriginalCenterEvaluationR50.Source.pointCharacter_apply,
      `Feit.E8A4OriginalCenterEvaluationR50.Source.centerEvaluation,
      `Feit.E8A4OriginalCenterEvaluationR50.Source.centerEvaluation_injective,
      `Feit.E8A4OriginalCenterEvaluationR50.Source.centerEvaluation_surjective,
      `Feit.E8A4OriginalCenterEvaluationR50.Source.centerEquiv,
      `Feit.E8A4OriginalCenterEvaluationR50.Source.original_center_card,
      `Feit.E8A4OriginalCenterEvaluationR50.Source.original_action_kernel] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4OriginalCenterEvaluationR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterEvaluationR50.Source.pointCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterEvaluationR50.Source.centerEvaluation_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterEvaluationR50.Source.centerEvaluation_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterEvaluationR50.Source.original_center_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalCenterEvaluationR50.Source.original_action_kernel
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source.mk
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source.pointCharacter
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source.pointCharacter_apply
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source.centerEvaluation
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source.centerEvaluation_injective
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source.centerEvaluation_surjective
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source.centerEquiv
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source.original_center_card
feit_report_type Feit.E8A4OriginalCenterEvaluationR50.Source.original_action_kernel
#print Feit.E8A4OriginalCenterEvaluationR50.Source.centerEvaluation_surjective
#print Feit.E8A4OriginalCenterEvaluationR50.Source.original_action_kernel

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4OriginalCenterEvaluationR50] do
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
