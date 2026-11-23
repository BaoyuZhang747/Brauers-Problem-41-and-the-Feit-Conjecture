import Feit.AxiomGate
import Feit.E6TwistedOriginalAmbientR46
import Feit.E6TwistedOriginalBranchInputsR46
import Feit.E6TwistedOriginalAllTwentyTwoR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Three NEW original twisted22 modules only: eighteen serialized checks,
fourteen limited proposition controls, three qualified reports/inventories.
Four action/character data definitions are not proposition controls. Raw
record forwarding receives no independent coverage credit. These structural
checks do not certify published source applicability or original dictionaries.
No prior mathematical module or audit is replayed. -/
run_cmd do
  for declaration in #[`Feit.E6TwistedOriginalAmbientR46.originalS_le_normal,
      `Feit.E6TwistedOriginalAmbientR46.originalS_normal,
      `Feit.E6TwistedOriginalAmbientR46.originalActor_injective,
      `Feit.E6TwistedOriginalAmbientR46.originalActor_surjective,
      `Feit.E6TwistedOriginalAmbientR46.originalActor_conjugation,
      `Feit.E6TwistedOriginalAmbientR46.originalProjection_surjective,
      `Feit.E6TwistedOriginalAmbientR46.originalProjection_kernel,
      `Feit.E6TwistedOriginalAmbientR46.originalProjection_lift,
      `Feit.E6TwistedOriginalAmbientR46.originalProjection_in_normal,
      `Feit.E6TwistedOriginalAmbientR46.same_character_value,
      `Feit.E6TwistedOriginalBranchInputsR46.original_principal_matched,
      `Feit.E6TwistedOriginalBranchInputsR46.original_cuspidal_matched,
      `Feit.E6TwistedOriginalAllTwentyTwoR46.principalInNormal_injective,
      `Feit.E6TwistedOriginalAllTwentyTwoR46.original_twisted_twenty_two_full_matched,
      `Feit.E6TwistedOriginalAmbientR46.originalSEquiv,
      `Feit.E6TwistedOriginalAmbientR46.originalActor,
      `Feit.E6TwistedOriginalAmbientR46.originalProjection,
      `Feit.E6TwistedOriginalAllTwentyTwoR46.principalInNormal] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedOriginalAmbientR46
feit_assert_module_axioms Feit.E6TwistedOriginalBranchInputsR46
feit_assert_module_axioms Feit.E6TwistedOriginalAllTwentyTwoR46
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.originalS_le_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.originalS_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.originalActor_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.originalActor_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.originalActor_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.originalProjection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.originalProjection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.originalProjection_lift
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.originalProjection_in_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAmbientR46.same_character_value
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalBranchInputsR46.original_principal_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalBranchInputsR46.original_cuspidal_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAllTwentyTwoR46.principalInNormal_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalAllTwentyTwoR46.original_twisted_twenty_two_full_matched
feit_report_type Feit.E6TwistedOriginalAmbientR46.same_character_value
feit_report_type Feit.E6TwistedOriginalBranchInputsR46.original_cuspidal_matched
feit_report_type Feit.E6TwistedOriginalAllTwentyTwoR46.original_twisted_twenty_two_full_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedOriginalAmbientR46, `Feit.E6TwistedOriginalBranchInputsR46, `Feit.E6TwistedOriginalAllTwentyTwoR46] do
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
