import Feit.AxiomGate
import Feit.TrialityA2OriginalOddMatchedR48
import Feit.TrialityA2PrimaryLineR48
import Feit.TrialityA2TwistedPrimaryR48
import Feit.TrialityA2EvenSourceR48
import Feit.TrialityA2OriginalEvenMatchedR48

/-! New-only T4 audit: odd and even branches keep their precise original
source assumptions. No earlier T2/T3/T5 audit is replayed. Type reports may
be elided; direct-conclusion controls are limited syntactic checks. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityA2OriginalOddMatchedR48.original_odd_all_three_matched,
    `Feit.TrialityA2PrimaryLineR48.rawLine,
    `Feit.TrialityA2PrimaryLineR48.lowerEquiv,
    `Feit.TrialityA2PrimaryLineR48.primaryLine,
    `Feit.TrialityA2PrimaryLineR48.primaryLine_normal,
    `Feit.TrialityA2PrimaryLineR48.primaryLine_actor,
    `Feit.TrialityA2PrimaryLineR48.primaryLine_values,
    `Feit.TrialityA2TwistedPrimaryR48.original_twisted_primary_extension,
    `Feit.TrialityA2EvenSourceR48.Source.upper_rational,
    `Feit.TrialityA2EvenSourceR48.Source.lower_third_field,
    `Feit.TrialityA2EvenSourceR48.Source.eta_values,
    `Feit.TrialityA2EvenSourceR48.Source.upper_invariant,
    `Feit.TrialityA2EvenSourceR48.Source.lower_invariant,
    `Feit.TrialityA2EvenSourceR48.Source.rho_invariant,
    `Feit.TrialityA2OriginalEvenMatchedR48.original_even_all_three_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[`Feit.TrialityA2EvenSourceR48.Source,
      `Feit.TrialityA2EvenSourceR48.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_INPUT_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected input type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityA2OriginalOddMatchedR48
feit_assert_module_axioms Feit.TrialityA2PrimaryLineR48
feit_assert_module_axioms Feit.TrialityA2TwistedPrimaryR48
feit_assert_module_axioms Feit.TrialityA2EvenSourceR48
feit_assert_module_axioms Feit.TrialityA2OriginalEvenMatchedR48
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalOddMatchedR48.original_odd_all_three_matched
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2PrimaryLineR48.primaryLine_normal
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2PrimaryLineR48.primaryLine_actor
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2PrimaryLineR48.primaryLine_values
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2TwistedPrimaryR48.original_twisted_primary_extension
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2EvenSourceR48.Source.upper_rational
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2EvenSourceR48.Source.lower_third_field
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2EvenSourceR48.Source.eta_values
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2EvenSourceR48.Source.upper_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2EvenSourceR48.Source.lower_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2EvenSourceR48.Source.rho_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalEvenMatchedR48.original_even_all_three_matched
feit_report_type Feit.TrialityA2EvenSourceR48.Source.mk
feit_report_type Feit.TrialityA2OriginalOddMatchedR48.original_odd_all_three_matched
feit_report_type Feit.TrialityA2TwistedPrimaryR48.original_twisted_primary_extension
feit_report_type Feit.TrialityA2OriginalEvenMatchedR48.original_even_all_three_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityA2OriginalOddMatchedR48,
      `Feit.TrialityA2PrimaryLineR48,
      `Feit.TrialityA2TwistedPrimaryR48,
      `Feit.TrialityA2EvenSourceR48,
      `Feit.TrialityA2OriginalEvenMatchedR48] do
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
