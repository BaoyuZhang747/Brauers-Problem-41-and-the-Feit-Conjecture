import Feit.AxiomGate
import Feit.E7MixedPrescribedReturnsR49

/-! New-only given-phase return connection audit. The selected phase
precedes original Lang geometry. The exact phase equation remains the native
ROOT given-j theorem output, not a cited source. No prior audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedPrescribedReturnsR49.same_prescribed_returns] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedPrescribedReturnsR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedPrescribedReturnsR49.same_prescribed_returns
feit_report_type Feit.E7MixedPrescribedReturnsR49.same_prescribed_returns
#print Feit.E7MixedPrescribedReturnsR49.same_prescribed_returns

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedPrescribedReturnsR49] do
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
