import Feit.AxiomGate
import Feit.HigherBSingletonUnequalRestrictionR56

/-! First new-only audit of the literal unequal involution and SAME-theta restriction.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonUnequalRestrictionR56.parameter,
      `Feit.HigherBSingletonUnequalRestrictionR56.parameter_plus_dimension,
      `Feit.HigherBSingletonUnequalRestrictionR56.parameter_minus_dimension,
      `Feit.HigherBSingletonUnequalRestrictionR56.parameter_not_conjugate,
      `Feit.HigherBSingletonUnequalRestrictionR56.exists_original_restriction] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonUnequalRestrictionR56
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonUnequalRestrictionR56.parameter_plus_dimension
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonUnequalRestrictionR56.parameter_minus_dimension
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonUnequalRestrictionR56.parameter_not_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonUnequalRestrictionR56.exists_original_restriction
feit_report_type Feit.HigherBSingletonUnequalRestrictionR56.parameter
#print Feit.HigherBSingletonUnequalRestrictionR56.parameter
feit_report_type Feit.HigherBSingletonUnequalRestrictionR56.parameter_plus_dimension
#print Feit.HigherBSingletonUnequalRestrictionR56.parameter_plus_dimension
feit_report_type Feit.HigherBSingletonUnequalRestrictionR56.parameter_minus_dimension
#print Feit.HigherBSingletonUnequalRestrictionR56.parameter_minus_dimension
feit_report_type Feit.HigherBSingletonUnequalRestrictionR56.parameter_not_conjugate
#print Feit.HigherBSingletonUnequalRestrictionR56.parameter_not_conjugate
feit_report_type Feit.HigherBSingletonUnequalRestrictionR56.exists_original_restriction
#print Feit.HigherBSingletonUnequalRestrictionR56.exists_original_restriction

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonUnequalRestrictionR56.parameter,
      `Feit.HigherBSingletonUnequalRestrictionR56.parameter_plus_dimension,
      `Feit.HigherBSingletonUnequalRestrictionR56.parameter_minus_dimension,
      `Feit.HigherBSingletonUnequalRestrictionR56.parameter_not_conjugate,
      `Feit.HigherBSingletonUnequalRestrictionR56.exists_original_restriction] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonUnequalRestrictionR56] do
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

