import Feit.AxiomGate
import Feit.TrialityOriginalSubsystemFiniteMapR55

/-! First new-only audit of the the original finite subsystem injection and same-field covariance.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalSubsystemFiniteMapR55.original_generated_covariance,
      `Feit.TrialityOriginalSubsystemFiniteMapR55.coefficientHom_injective,
      `Feit.TrialityOriginalSubsystemFiniteMapR55.coefficientHom_fixed,
      `Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map,
      `Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map_injective,
      `Feit.TrialityOriginalSubsystemFiniteMapR55.original_coefficient_naturality,
      `Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map_field_covariance] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalSubsystemFiniteMapR55
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalSubsystemFiniteMapR55.original_generated_covariance
feit_report_type Feit.TrialityOriginalSubsystemFiniteMapR55.original_generated_covariance
#print Feit.TrialityOriginalSubsystemFiniteMapR55.original_generated_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalSubsystemFiniteMapR55.coefficientHom_injective
feit_report_type Feit.TrialityOriginalSubsystemFiniteMapR55.coefficientHom_injective
#print Feit.TrialityOriginalSubsystemFiniteMapR55.coefficientHom_injective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalSubsystemFiniteMapR55.coefficientHom_fixed
feit_report_type Feit.TrialityOriginalSubsystemFiniteMapR55.coefficientHom_fixed
#print Feit.TrialityOriginalSubsystemFiniteMapR55.coefficientHom_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map
feit_report_type Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map
#print Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map_injective
feit_report_type Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map_injective
#print Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map_injective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalSubsystemFiniteMapR55.original_coefficient_naturality
feit_report_type Feit.TrialityOriginalSubsystemFiniteMapR55.original_coefficient_naturality
#print Feit.TrialityOriginalSubsystemFiniteMapR55.original_coefficient_naturality
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map_field_covariance
feit_report_type Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map_field_covariance
#print Feit.TrialityOriginalSubsystemFiniteMapR55.original_finite_map_field_covariance

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalSubsystemFiniteMapR55] do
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

