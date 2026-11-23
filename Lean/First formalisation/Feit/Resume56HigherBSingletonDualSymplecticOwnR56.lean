import Feit.AxiomGate
import Feit.HigherBSingletonDualSymplecticR56

/-! First new-only audit of the literal split dual symplectic form, parameter, central negative and faithful matrix inclusion.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonDualSymplecticR56.Index,
      `Feit.HigherBSingletonDualSymplecticR56.pairedForm,
      `Feit.HigherBSingletonDualSymplecticR56.form,
      `Feit.HigherBSingletonDualSymplecticR56.form_square,
      `Feit.HigherBSingletonDualSymplecticR56.form_transpose,
      `Feit.HigherBSingletonDualSymplecticR56.symplectic,
      `Feit.HigherBSingletonDualSymplecticR56.representation,
      `Feit.HigherBSingletonDualSymplecticR56.representation_injective,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter,
      `Feit.HigherBSingletonDualSymplecticR56.centralNegative,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter_matrix,
      `Feit.HigherBSingletonDualSymplecticR56.centralNegative_matrix,
      `Feit.HigherBSingletonDualSymplecticR56.centralNegative_commutes,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter_order,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter_not_conjugate,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter_coefficients,
      `Feit.HigherBSingletonDualSymplecticR56.centralNegative_coefficients] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonDualSymplecticR56
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.form_square
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.form_transpose
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.representation_injective
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.originalParameter_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.centralNegative_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.centralNegative_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.originalParameter_order
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.originalParameter_not_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.originalParameter_coefficients
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDualSymplecticR56.centralNegative_coefficients
feit_report_type Feit.HigherBSingletonDualSymplecticR56.Index
#print Feit.HigherBSingletonDualSymplecticR56.Index
feit_report_type Feit.HigherBSingletonDualSymplecticR56.pairedForm
#print Feit.HigherBSingletonDualSymplecticR56.pairedForm
feit_report_type Feit.HigherBSingletonDualSymplecticR56.form
#print Feit.HigherBSingletonDualSymplecticR56.form
feit_report_type Feit.HigherBSingletonDualSymplecticR56.form_square
#print Feit.HigherBSingletonDualSymplecticR56.form_square
feit_report_type Feit.HigherBSingletonDualSymplecticR56.form_transpose
#print Feit.HigherBSingletonDualSymplecticR56.form_transpose
feit_report_type Feit.HigherBSingletonDualSymplecticR56.symplectic
#print Feit.HigherBSingletonDualSymplecticR56.symplectic
feit_report_type Feit.HigherBSingletonDualSymplecticR56.representation
#print Feit.HigherBSingletonDualSymplecticR56.representation
feit_report_type Feit.HigherBSingletonDualSymplecticR56.representation_injective
#print Feit.HigherBSingletonDualSymplecticR56.representation_injective
feit_report_type Feit.HigherBSingletonDualSymplecticR56.originalParameter
#print Feit.HigherBSingletonDualSymplecticR56.originalParameter
feit_report_type Feit.HigherBSingletonDualSymplecticR56.centralNegative
#print Feit.HigherBSingletonDualSymplecticR56.centralNegative
feit_report_type Feit.HigherBSingletonDualSymplecticR56.originalParameter_matrix
#print Feit.HigherBSingletonDualSymplecticR56.originalParameter_matrix
feit_report_type Feit.HigherBSingletonDualSymplecticR56.centralNegative_matrix
#print Feit.HigherBSingletonDualSymplecticR56.centralNegative_matrix
feit_report_type Feit.HigherBSingletonDualSymplecticR56.centralNegative_commutes
#print Feit.HigherBSingletonDualSymplecticR56.centralNegative_commutes
feit_report_type Feit.HigherBSingletonDualSymplecticR56.originalParameter_order
#print Feit.HigherBSingletonDualSymplecticR56.originalParameter_order
feit_report_type Feit.HigherBSingletonDualSymplecticR56.originalParameter_not_conjugate
#print Feit.HigherBSingletonDualSymplecticR56.originalParameter_not_conjugate
feit_report_type Feit.HigherBSingletonDualSymplecticR56.originalParameter_coefficients
#print Feit.HigherBSingletonDualSymplecticR56.originalParameter_coefficients
feit_report_type Feit.HigherBSingletonDualSymplecticR56.centralNegative_coefficients
#print Feit.HigherBSingletonDualSymplecticR56.centralNegative_coefficients

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonDualSymplecticR56.Index,
      `Feit.HigherBSingletonDualSymplecticR56.pairedForm,
      `Feit.HigherBSingletonDualSymplecticR56.form,
      `Feit.HigherBSingletonDualSymplecticR56.form_square,
      `Feit.HigherBSingletonDualSymplecticR56.form_transpose,
      `Feit.HigherBSingletonDualSymplecticR56.symplectic,
      `Feit.HigherBSingletonDualSymplecticR56.representation,
      `Feit.HigherBSingletonDualSymplecticR56.representation_injective,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter,
      `Feit.HigherBSingletonDualSymplecticR56.centralNegative,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter_matrix,
      `Feit.HigherBSingletonDualSymplecticR56.centralNegative_matrix,
      `Feit.HigherBSingletonDualSymplecticR56.centralNegative_commutes,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter_order,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter_not_conjugate,
      `Feit.HigherBSingletonDualSymplecticR56.originalParameter_coefficients,
      `Feit.HigherBSingletonDualSymplecticR56.centralNegative_coefficients] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonDualSymplecticR56] do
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

