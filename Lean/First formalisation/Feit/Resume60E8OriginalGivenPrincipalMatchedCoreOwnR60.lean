import Feit.AxiomGate
import Feit.E8OriginalGivenPrincipalMatchedCoreR60

/-! First new-only audit of the fixed-data core and all moved declarations.
Actual core mathematical pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8OriginalGivenPrincipalMatchedR58.ambient_family_covariance,
      `Feit.E8OriginalGivenPrincipalMatchedR58.equal_full_actor,
      `Feit.E8OriginalGivenPrincipalMatchedR58.FixedData.matched_from_tensor] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8OriginalGivenPrincipalMatchedCoreR60
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalGivenPrincipalMatchedR58.ambient_family_covariance
feit_report_type Feit.E8OriginalGivenPrincipalMatchedR58.ambient_family_covariance
#print Feit.E8OriginalGivenPrincipalMatchedR58.ambient_family_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalGivenPrincipalMatchedR58.equal_full_actor
feit_report_type Feit.E8OriginalGivenPrincipalMatchedR58.equal_full_actor
#print Feit.E8OriginalGivenPrincipalMatchedR58.equal_full_actor
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalGivenPrincipalMatchedR58.FixedData.matched_from_tensor
feit_report_type Feit.E8OriginalGivenPrincipalMatchedR58.FixedData.matched_from_tensor
#print Feit.E8OriginalGivenPrincipalMatchedR58.FixedData.matched_from_tensor

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
        `Feit.E8OriginalGivenPrincipalMatchedR58.ambient_family_covariance,
        `Feit.E8OriginalGivenPrincipalMatchedR58.equal_full_actor,
        `Feit.E8OriginalGivenPrincipalMatchedR58.FixedData.matched_from_tensor] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8OriginalGivenPrincipalMatchedCoreR60] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

