import Feit.AxiomGate
import Feit.E8RealOddOriginalActorCharactersR51
import Feit.E8RealOddOriginalGivenActorMatchedR51

/-! First focused audit of the actual given-actor character invariance and matched realization. Earlier odd extensions and coordinate audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8RealOddOriginalActorCharactersR51.original_actor_stabilizes,
      `Feit.E8RealOddOriginalActorCharactersR51.original_upper_invariance,
      `Feit.E8RealOddOriginalActorCharactersR51.original_lower_invariance,
      `Feit.E8RealOddOriginalActorCharactersR51.original_pulled_real_fields,
      `Feit.E8RealOddOriginalGivenActorMatchedR51.original_odd_matched_on_actor,
      `Feit.E8RealOddOriginalGivenActorMatchedR51.original_given_actor_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalActorCharactersR51
feit_assert_module_axioms Feit.E8RealOddOriginalGivenActorMatchedR51

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8RealOddOriginalActorCharactersR51,
      `Feit.E8RealOddOriginalGivenActorMatchedR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName}: {declaration} kind={kind}"

feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCharactersR51.original_actor_stabilizes
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCharactersR51.original_upper_invariance
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCharactersR51.original_lower_invariance
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCharactersR51.original_pulled_real_fields
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalGivenActorMatchedR51.original_odd_matched_on_actor
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalGivenActorMatchedR51.original_given_actor_realization
feit_report_type Feit.E8RealOddOriginalActorCharactersR51.original_actor_stabilizes
feit_report_type Feit.E8RealOddOriginalActorCharactersR51.original_upper_invariance
feit_report_type Feit.E8RealOddOriginalActorCharactersR51.original_lower_invariance
feit_report_type Feit.E8RealOddOriginalActorCharactersR51.original_pulled_real_fields
feit_report_type Feit.E8RealOddOriginalGivenActorMatchedR51.original_odd_matched_on_actor
feit_report_type Feit.E8RealOddOriginalGivenActorMatchedR51.original_given_actor_realization
set_option pp.proofs true in
#print Feit.E8RealOddOriginalActorCharactersR51.original_lower_invariance
set_option pp.proofs true in
#print Feit.E8RealOddOriginalGivenActorMatchedR51.original_given_actor_realization
