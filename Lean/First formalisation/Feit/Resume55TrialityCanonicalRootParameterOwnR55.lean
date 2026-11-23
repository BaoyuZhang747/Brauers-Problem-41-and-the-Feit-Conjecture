import Feit.AxiomGate
import Feit.TrialityCanonicalRootParameterR55

/-! First new-only audit of canonical root-parameter covariance on the same algebraic subsystem.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityCanonicalRootParameterR55.map_generator,
      `Feit.TrialityCanonicalRootParameterR55.original_parameter_diagram,
      `Feit.TrialityCanonicalRootParameterR55.original_algebraic_covariance,
      `Feit.TrialityCanonicalRootParameterR55.original_q_parameter_diagram] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityCanonicalRootParameterR55
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCanonicalRootParameterR55.map_generator
feit_report_type Feit.TrialityCanonicalRootParameterR55.map_generator
#print Feit.TrialityCanonicalRootParameterR55.map_generator
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCanonicalRootParameterR55.original_parameter_diagram
feit_report_type Feit.TrialityCanonicalRootParameterR55.original_parameter_diagram
#print Feit.TrialityCanonicalRootParameterR55.original_parameter_diagram
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCanonicalRootParameterR55.original_algebraic_covariance
feit_report_type Feit.TrialityCanonicalRootParameterR55.original_algebraic_covariance
#print Feit.TrialityCanonicalRootParameterR55.original_algebraic_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCanonicalRootParameterR55.original_q_parameter_diagram
feit_report_type Feit.TrialityCanonicalRootParameterR55.original_q_parameter_diagram
#print Feit.TrialityCanonicalRootParameterR55.original_q_parameter_diagram

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityCanonicalRootParameterR55] do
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
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Complete-inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Complete-inventory value contains a placeholder: {declaration}"

