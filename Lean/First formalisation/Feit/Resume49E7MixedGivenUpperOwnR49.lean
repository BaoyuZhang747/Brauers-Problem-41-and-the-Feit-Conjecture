import Feit.AxiomGate
import Feit.E7MixedGivenUpperR49

/-! New-only generic given-chi/X upper assembly audit. Select R/U once,
retain their prescribed full traces and normal restriction, and derive
same P factor and normal rho trace. Exact original quotient model is used;
no original-nine supplier or previous upper-audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedGivenUpperR49.exists_given_upper_data] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedGivenUpperR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedGivenUpperR49.exists_given_upper_data
feit_report_type Feit.E7MixedGivenUpperR49.exists_given_upper_data
#print Feit.E7MixedGivenUpperR49.exists_given_upper_data

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedGivenUpperR49] do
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
