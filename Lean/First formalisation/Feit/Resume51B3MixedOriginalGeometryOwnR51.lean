import Feit.AxiomGate
import Feit.B3MixedOriginalLangPhaseR50
import Feit.B3MixedOriginalNormalInductionR51
import Feit.B3MixedOriginalCommonPhaseR51
import Feit.B3MixedOriginalLowerPhaseR51
import Feit.B3MixedOriginalRootPairR51

/-! First new-only B3 mixed geometry cohort. Twelve selected serialized
values, five complete module gates/inventories and eleven limited direct
controls. The square is derived from the literal coroot(-1) image using
the retained rank-one matrix calculation. Original root maps, GG/AC pairing, actor binding,
lower properness and the ninth HC source application remain separate.
This is the FIRST audit of retained LangPhase, not a replay of its proof
or the four previously audited R50 mixed return modules. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.B3MixedOriginalLangPhaseR50.original_field_lift,
    `Feit.B3MixedOriginalLangPhaseR50.original_corrected_field_square,
    `Feit.B3MixedOriginalLangPhaseR50.original_conjugated_line_fixed,
    `Feit.B3MixedOriginalNormalInductionR51.carrier_cover,
    `Feit.B3MixedOriginalNormalInductionR51.originalInduced,
    `Feit.B3MixedOriginalNormalInductionR51.normalInduced_eq_original,
    `Feit.B3MixedOriginalCommonPhaseR51.original_upper_common_phase,
    `Feit.B3MixedOriginalLowerPhaseR51.original_lower_common_phase,
    `Feit.B3MixedOriginalLowerPhaseR51.linear_character_return,
    `Feit.B3MixedOriginalRootPairR51.original_root_orders,
    `Feit.B3MixedOriginalRootPairR51.original_root_square,
    `Feit.B3MixedOriginalRootPairR51.original_pair_line] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3MixedOriginalLangPhaseR50
feit_assert_module_axioms Feit.B3MixedOriginalNormalInductionR51
feit_assert_module_axioms Feit.B3MixedOriginalCommonPhaseR51
feit_assert_module_axioms Feit.B3MixedOriginalLowerPhaseR51
feit_assert_module_axioms Feit.B3MixedOriginalRootPairR51
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLangPhaseR50.original_field_lift
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLangPhaseR50.original_corrected_field_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLangPhaseR50.original_conjugated_line_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalNormalInductionR51.carrier_cover
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalNormalInductionR51.normalInduced_eq_original
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCommonPhaseR51.original_upper_common_phase
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerPhaseR51.original_lower_common_phase
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerPhaseR51.linear_character_return
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalRootPairR51.original_root_orders
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalRootPairR51.original_root_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalRootPairR51.original_pair_line
feit_report_type Feit.B3MixedOriginalLangPhaseR50.original_field_lift
feit_report_type Feit.B3MixedOriginalLangPhaseR50.original_corrected_field_square
feit_report_type Feit.B3MixedOriginalLangPhaseR50.original_conjugated_line_fixed
feit_report_type Feit.B3MixedOriginalNormalInductionR51.carrier_cover
feit_report_type Feit.B3MixedOriginalNormalInductionR51.originalInduced
feit_report_type Feit.B3MixedOriginalNormalInductionR51.normalInduced_eq_original
feit_report_type Feit.B3MixedOriginalCommonPhaseR51.original_upper_common_phase
feit_report_type Feit.B3MixedOriginalLowerPhaseR51.original_lower_common_phase
feit_report_type Feit.B3MixedOriginalLowerPhaseR51.linear_character_return
feit_report_type Feit.B3MixedOriginalRootPairR51.original_root_orders
feit_report_type Feit.B3MixedOriginalRootPairR51.original_root_square
feit_report_type Feit.B3MixedOriginalRootPairR51.original_pair_line

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.B3MixedOriginalLangPhaseR50,
    `Feit.B3MixedOriginalNormalInductionR51,
    `Feit.B3MixedOriginalCommonPhaseR51,
    `Feit.B3MixedOriginalLowerPhaseR51,
    `Feit.B3MixedOriginalRootPairR51] do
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
