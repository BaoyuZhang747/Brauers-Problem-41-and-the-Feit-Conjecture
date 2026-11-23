import Feit.AxiomGate
import Feit.TrialityOriginalDualTorusTypeR51

/-! First new-only rational-lattice torus-type audit. Earlier geometric audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.TrialityOriginalDualTorusTypeR51.diagonal,
    `Feit.TrialityOriginalDualTorusTypeR51.scale,
    `Feit.TrialityOriginalDualTorusTypeR51.actualCycle,
    `Feit.TrialityOriginalDualTorusTypeR51.firstSlot,
    `Feit.TrialityOriginalDualTorusTypeR51.lastSlot,
    `Feit.TrialityOriginalDualTorusTypeR51.dualWord,
    `Feit.TrialityOriginalDualTorusTypeR51.scale_first,
    `Feit.TrialityOriginalDualTorusTypeR51.scale_cycle,
    `Feit.TrialityOriginalDualTorusTypeR51.scale_first_slot_commutes,
    `Feit.TrialityOriginalDualTorusTypeR51.dual_word_intertwines,
    `Feit.TrialityOriginalDualTorusTypeR51.move_first_type_to_last,
    `Feit.TrialityOriginalDualTorusTypeR51.original_normalized_type] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalDualTorusTypeR51
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualTorusTypeR51.scale_first
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.scale_first
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualTorusTypeR51.scale_cycle
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.scale_cycle
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualTorusTypeR51.scale_first_slot_commutes
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.scale_first_slot_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualTorusTypeR51.dual_word_intertwines
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.dual_word_intertwines
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualTorusTypeR51.move_first_type_to_last
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.move_first_type_to_last
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualTorusTypeR51.original_normalized_type
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.original_normalized_type
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.diagonal
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.scale
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.actualCycle
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.firstSlot
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.lastSlot
feit_report_type Feit.TrialityOriginalDualTorusTypeR51.dualWord

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalDualTorusTypeR51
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
