import Feit.AxiomGate
import Feit.TrialityOriginalProductTraceR50

/-! New-only original T3 varying-product trace comparison audit.
Two selected values, one module gate/inventory, one limited control and
two bounded20k reports plus comparisonData print. Actual geometry and
separate normal-only radical/series application remain explicit.
No old skew-word geometry or compact-support proof audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalProductTraceR50.comparisonData,
      `Feit.TrialityOriginalProductTraceR50.original_product_euler_trace] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalProductTraceR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalProductTraceR50.original_product_euler_trace
feit_report_type Feit.TrialityOriginalProductTraceR50.original_product_euler_trace
feit_report_type Feit.TrialityOriginalProductTraceR50.comparisonData
#print Feit.TrialityOriginalProductTraceR50.comparisonData

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalProductTraceR50] do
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
