import Feit.AxiomGate
import Feit.EvenDOriginalCyclicLeviActorR50
import Feit.EvenDOriginalCharacterSelectedLeviR50
import Feit.EvenDOriginalNormalOperatorsR50

/-! First new-only audit of the canonical corrected cyclic Levi actor and
direct original-character selected-Levi conclusion, plus the same normal-only
operator comparison. Ten stored values (three definitions), seven limited
direct controls, ten bounded type reports and three module gates/inventories.
All three exact math parents must pass
before this first audit. Original source applications and strict whole hold
remain explicit; no CharacterRoot or earlier selected-beta audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalCyclicLeviActorR50.cyclicToLevi,
    `Feit.EvenDOriginalCyclicLeviActorR50.cyclicLower,
    `Feit.EvenDOriginalCyclicLeviActorR50.cyclicLower_apply,
    `Feit.EvenDOriginalCyclicLeviActorR50.cyclicLower_series,
    `Feit.EvenDOriginalCyclicLeviActorR50.corrected_cyclic_full,
    `Feit.EvenDOriginalCyclicLeviActorR50.original_corrected_cyclic_selected_Levi,
    `Feit.EvenDOriginalCharacterSelectedLeviR50.original_character_selected_Levi,
    `Feit.EvenDOriginalNormalOperatorsR50.varyingComparison,
    `Feit.EvenDOriginalNormalOperatorsR50.original_normal_operator,
    `Feit.EvenDOriginalNormalOperatorsR50.source_of_original_normal_operators] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalCyclicLeviActorR50
feit_assert_module_axioms Feit.EvenDOriginalCharacterSelectedLeviR50
feit_assert_module_axioms Feit.EvenDOriginalNormalOperatorsR50
feit_report_type Feit.EvenDOriginalCyclicLeviActorR50.cyclicToLevi
feit_report_type Feit.EvenDOriginalCyclicLeviActorR50.cyclicLower
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCyclicLeviActorR50.cyclicLower_apply
feit_report_type Feit.EvenDOriginalCyclicLeviActorR50.cyclicLower_apply
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCyclicLeviActorR50.cyclicLower_series
feit_report_type Feit.EvenDOriginalCyclicLeviActorR50.cyclicLower_series
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCyclicLeviActorR50.corrected_cyclic_full
feit_report_type Feit.EvenDOriginalCyclicLeviActorR50.corrected_cyclic_full
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCyclicLeviActorR50.original_corrected_cyclic_selected_Levi
feit_report_type Feit.EvenDOriginalCyclicLeviActorR50.original_corrected_cyclic_selected_Levi
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCharacterSelectedLeviR50.original_character_selected_Levi
feit_report_type Feit.EvenDOriginalCharacterSelectedLeviR50.original_character_selected_Levi
feit_report_type Feit.EvenDOriginalNormalOperatorsR50.varyingComparison
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalNormalOperatorsR50.original_normal_operator
feit_report_type Feit.EvenDOriginalNormalOperatorsR50.original_normal_operator
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalNormalOperatorsR50.source_of_original_normal_operators
feit_report_type Feit.EvenDOriginalNormalOperatorsR50.source_of_original_normal_operators

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalCyclicLeviActorR50,
      `Feit.EvenDOriginalCharacterSelectedLeviR50,
      `Feit.EvenDOriginalNormalOperatorsR50] do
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
