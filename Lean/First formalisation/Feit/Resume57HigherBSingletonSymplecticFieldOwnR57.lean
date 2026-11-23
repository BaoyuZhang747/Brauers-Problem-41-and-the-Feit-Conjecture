import Feit.AxiomGate
import Feit.HigherBSingletonSymplecticFieldR57

/-! First new-only audit of the same symplectic coefficient action, centralizer restriction and precise Jordan source constructor.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonSymplecticFieldR57.pairedForm_coefficients,
      `Feit.HigherBSingletonSymplecticFieldR57.form_coefficients,
      `Feit.HigherBSingletonSymplecticFieldR57.coefficients_mem,
      `Feit.HigherBSingletonSymplecticFieldR57.fieldAction,
      `Feit.HigherBSingletonSymplecticFieldR57.fieldAction_matrix,
      `Feit.HigherBSingletonSymplecticFieldR57.fieldAction_parameter,
      `Feit.HigherBSingletonSymplecticFieldR57.fieldAction_centralNegative,
      `Feit.HigherBSingletonSymplecticFieldR57.centralizerField,
      `Feit.HigherBSingletonSymplecticFieldR57.centralizerField_value,
      `Feit.HigherBSingletonSymplecticFieldR57.toSource] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonSymplecticFieldR57
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFieldR57.pairedForm_coefficients
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFieldR57.form_coefficients
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFieldR57.coefficients_mem
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFieldR57.fieldAction_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFieldR57.fieldAction_parameter
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFieldR57.fieldAction_centralNegative
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticFieldR57.centralizerField_value
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.pairedForm_coefficients
#print Feit.HigherBSingletonSymplecticFieldR57.pairedForm_coefficients
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.form_coefficients
#print Feit.HigherBSingletonSymplecticFieldR57.form_coefficients
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.coefficients_mem
#print Feit.HigherBSingletonSymplecticFieldR57.coefficients_mem
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.fieldAction
#print Feit.HigherBSingletonSymplecticFieldR57.fieldAction
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.fieldAction_matrix
#print Feit.HigherBSingletonSymplecticFieldR57.fieldAction_matrix
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.fieldAction_parameter
#print Feit.HigherBSingletonSymplecticFieldR57.fieldAction_parameter
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.fieldAction_centralNegative
#print Feit.HigherBSingletonSymplecticFieldR57.fieldAction_centralNegative
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.centralizerField
#print Feit.HigherBSingletonSymplecticFieldR57.centralizerField
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.centralizerField_value
#print Feit.HigherBSingletonSymplecticFieldR57.centralizerField_value
feit_report_type Feit.HigherBSingletonSymplecticFieldR57.toSource
#print Feit.HigherBSingletonSymplecticFieldR57.toSource

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonSymplecticFieldR57.pairedForm_coefficients,
      `Feit.HigherBSingletonSymplecticFieldR57.form_coefficients,
      `Feit.HigherBSingletonSymplecticFieldR57.coefficients_mem,
      `Feit.HigherBSingletonSymplecticFieldR57.fieldAction,
      `Feit.HigherBSingletonSymplecticFieldR57.fieldAction_matrix,
      `Feit.HigherBSingletonSymplecticFieldR57.fieldAction_parameter,
      `Feit.HigherBSingletonSymplecticFieldR57.fieldAction_centralNegative,
      `Feit.HigherBSingletonSymplecticFieldR57.centralizerField,
      `Feit.HigherBSingletonSymplecticFieldR57.centralizerField_value,
      `Feit.HigherBSingletonSymplecticFieldR57.toSource] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonSymplecticFieldR57] do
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

