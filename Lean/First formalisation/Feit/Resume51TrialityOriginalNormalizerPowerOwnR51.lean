import Feit.AxiomGate
import Feit.TrialityOriginalNormalizerPowerR51

/-! First new-only audit of the original T4 normalizer orbit deduction. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalNormalizerPowerR51.original_nat_power,
      `Feit.TrialityOriginalNormalizerPowerR51.original_integer_power,
      `Feit.TrialityOriginalNormalizerPowerR51.original_q_power_class] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalNormalizerPowerR51
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalizerPowerR51.original_nat_power
feit_report_type Feit.TrialityOriginalNormalizerPowerR51.original_nat_power
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalizerPowerR51.original_integer_power
feit_report_type Feit.TrialityOriginalNormalizerPowerR51.original_integer_power
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalizerPowerR51.original_q_power_class
feit_report_type Feit.TrialityOriginalNormalizerPowerR51.original_q_power_class
#print Feit.TrialityOriginalNormalizerPowerR51.original_q_power_class

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalNormalizerPowerR51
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
