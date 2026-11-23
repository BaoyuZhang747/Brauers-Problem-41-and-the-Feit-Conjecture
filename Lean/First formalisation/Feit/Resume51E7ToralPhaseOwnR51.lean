import Feit.AxiomGate
import Feit.E7ToralTwoPrimePhaseR51
import Feit.E7ToralCyclotomicRatioR51
import Feit.E7ToralOriginalReturnPhaseR51

/-! First new-only cohort. The independently audited two-generator
propagation parent is retained and is not audited a second time. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7ToralTwoPrimePhaseR51.cocycle_power_fixed,
      `Feit.E7ToralTwoPrimePhaseR51.primary_support,
      `Feit.E7ToralTwoPrimePhaseR51.exists_single_exponent,
      `Feit.E7ToralTwoPrimePhaseR51.original_two_prime_phase,
      `Feit.E7ToralCyclotomicRatioR51.primitive_ratio_of_power,
      `Feit.E7ToralOriginalReturnPhaseR51.closureEvaluation,
      `Feit.E7ToralOriginalReturnPhaseR51.coefficient_fixed_of_root_fixed,
      `Feit.E7ToralOriginalReturnPhaseR51.ratio_power,
      `Feit.E7ToralOriginalReturnPhaseR51.exists_original_phase] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7ToralTwoPrimePhaseR51
feit_assert_module_axioms Feit.E7ToralCyclotomicRatioR51
feit_assert_module_axioms Feit.E7ToralOriginalReturnPhaseR51
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralTwoPrimePhaseR51.cocycle_power_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralTwoPrimePhaseR51.primary_support
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralTwoPrimePhaseR51.exists_single_exponent
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralTwoPrimePhaseR51.original_two_prime_phase
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralCyclotomicRatioR51.primitive_ratio_of_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralOriginalReturnPhaseR51.coefficient_fixed_of_root_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralOriginalReturnPhaseR51.ratio_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralOriginalReturnPhaseR51.exists_original_phase
feit_report_type Feit.E7ToralTwoPrimePhaseR51.cocycle_power_fixed
feit_report_type Feit.E7ToralTwoPrimePhaseR51.primary_support
feit_report_type Feit.E7ToralTwoPrimePhaseR51.exists_single_exponent
feit_report_type Feit.E7ToralTwoPrimePhaseR51.original_two_prime_phase
feit_report_type Feit.E7ToralCyclotomicRatioR51.primitive_ratio_of_power
feit_report_type Feit.E7ToralOriginalReturnPhaseR51.closureEvaluation
feit_report_type Feit.E7ToralOriginalReturnPhaseR51.coefficient_fixed_of_root_fixed
feit_report_type Feit.E7ToralOriginalReturnPhaseR51.ratio_power
feit_report_type Feit.E7ToralOriginalReturnPhaseR51.exists_original_phase
#print Feit.E7ToralOriginalReturnPhaseR51.closureEvaluation
#print Feit.E7ToralOriginalReturnPhaseR51.exists_original_phase

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7ToralTwoPrimePhaseR51,
      `Feit.E7ToralCyclotomicRatioR51, `Feit.E7ToralOriginalReturnPhaseR51] do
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
