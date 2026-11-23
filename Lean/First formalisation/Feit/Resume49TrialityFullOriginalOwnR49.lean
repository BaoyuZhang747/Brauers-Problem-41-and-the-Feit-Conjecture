import Feit.AxiomGate
import Feit.TrialityOriginalFullRealizationR48
import Feit.TrialitySelectedActorAtR48
import Feit.TrialityNontoralFullOriginalR48
import Feit.TrialityToralFullOriginalR48
import Feit.TrialityA2OddFullOriginalR48
import Feit.TrialityA2EvenFullOriginalR48

/-! Only the six new full-original transport/conclusion modules. The
selected/full realization definitions take internally constructed pairs and
receive no independent source credit. Four final callers construct pairs
from their exact sources. Existing T3/T4/T5 proofs/audits are not replayed.
Type reports are bounded and direct-conclusion controls are limited.
The three scoped endpoints return the manuscript original-S relation and
source-built lower field. Extra original-coordinate WORK is not claimed;
the previous compact Even Source draft was never accepted/exported. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityOriginalFullRealizationR48.originalCharacter,
    `Feit.TrialityOriginalFullRealizationR48.selectedPower,
    `Feit.TrialityOriginalFullRealizationR48.selected_invariant,
    `Feit.TrialityOriginalFullRealizationR48.selectedRealization,
    `Feit.TrialityOriginalFullRealizationR48.selectedRealization_alpha,
    `Feit.TrialityOriginalFullRealizationR48.fullRealization,
    `Feit.TrialityOriginalFullRealizationR48.fullRealization_alpha,
    `Feit.TrialityOriginalFullRealizationR48.generator_invariant,
    `Feit.TrialitySelectedActorAtR48.invariant,
    `Feit.TrialitySelectedActorAtR48.centralizer,
    `Feit.TrialitySelectedActorAtR48.action_image,
    `Feit.TrialitySelectedActorAtR48.realization,
    `Feit.TrialitySelectedActorAtR48.realization_alpha,
    `Feit.TrialityNontoralFullOriginalR48.original_nontoral_full_stabilizer,
    `Feit.TrialityToralFullOriginalR48.original_toral_full_stabilizer,
    `Feit.TrialityA2OddFullOriginalR48.original_odd_full_stabilizer,
    `Feit.TrialityA2EvenFullOriginalR48.original_even_full_stabilizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalFullRealizationR48
feit_assert_module_axioms Feit.TrialitySelectedActorAtR48
feit_assert_module_axioms Feit.TrialityNontoralFullOriginalR48
feit_assert_module_axioms Feit.TrialityToralFullOriginalR48
feit_assert_module_axioms Feit.TrialityA2OddFullOriginalR48
feit_assert_module_axioms Feit.TrialityA2EvenFullOriginalR48
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFullRealizationR48.selected_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFullRealizationR48.selectedRealization_alpha
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFullRealizationR48.fullRealization_alpha
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFullRealizationR48.generator_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySelectedActorAtR48.invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySelectedActorAtR48.centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySelectedActorAtR48.action_image
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySelectedActorAtR48.realization_alpha
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralFullOriginalR48.original_nontoral_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityToralFullOriginalR48.original_toral_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OddFullOriginalR48.original_odd_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2EvenFullOriginalR48.original_even_full_stabilizer
feit_report_type Feit.TrialityOriginalFullRealizationR48.selectedRealization
feit_report_type Feit.TrialityOriginalFullRealizationR48.fullRealization
feit_report_type Feit.TrialitySelectedActorAtR48.realization
feit_report_type Feit.TrialityNontoralFullOriginalR48.original_nontoral_full_stabilizer
feit_report_type Feit.TrialityToralFullOriginalR48.original_toral_full_stabilizer
feit_report_type Feit.TrialityA2OddFullOriginalR48.original_odd_full_stabilizer
feit_report_type Feit.TrialityA2EvenFullOriginalR48.original_even_full_stabilizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalFullRealizationR48,
      `Feit.TrialitySelectedActorAtR48,
      `Feit.TrialityNontoralFullOriginalR48,
      `Feit.TrialityToralFullOriginalR48,
      `Feit.TrialityA2OddFullOriginalR48,
      `Feit.TrialityA2EvenFullOriginalR48] do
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
