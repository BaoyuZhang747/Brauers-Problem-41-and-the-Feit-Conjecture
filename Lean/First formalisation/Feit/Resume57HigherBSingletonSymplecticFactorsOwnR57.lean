import Feit.AxiomGate
import Feit.HigherBSingletonSymplecticFactorsR57

/-! First new-only audit of the same symplectic centralizer block factors and coefficient compatibility.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonSymplecticFactorsR57.factorForm,
      `Feit.HigherBSingletonSymplecticFactorsR57.factorGroup,
      `Feit.HigherBSingletonSymplecticFactorsR57.factorsHom,
      `Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv,
      `Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_matrix,
      `Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_reconstruct,
      `Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_coefficients] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonSymplecticFactorsR57
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_reconstruct
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_coefficients
feit_report_type Feit.HigherBSingletonSymplecticFactorsR57.factorForm
#print Feit.HigherBSingletonSymplecticFactorsR57.factorForm
feit_report_type Feit.HigherBSingletonSymplecticFactorsR57.factorGroup
#print Feit.HigherBSingletonSymplecticFactorsR57.factorGroup
feit_report_type Feit.HigherBSingletonSymplecticFactorsR57.factorsHom
#print Feit.HigherBSingletonSymplecticFactorsR57.factorsHom
feit_report_type Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv
#print Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv
feit_report_type Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_matrix
#print Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_matrix
feit_report_type Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_reconstruct
#print Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_reconstruct
feit_report_type Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_coefficients
#print Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_coefficients

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonSymplecticFactorsR57.factorForm,
      `Feit.HigherBSingletonSymplecticFactorsR57.factorGroup,
      `Feit.HigherBSingletonSymplecticFactorsR57.factorsHom,
      `Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv,
      `Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_matrix,
      `Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_reconstruct,
      `Feit.HigherBSingletonSymplecticFactorsR57.centralizerEquiv_coefficients] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonSymplecticFactorsR57] do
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

