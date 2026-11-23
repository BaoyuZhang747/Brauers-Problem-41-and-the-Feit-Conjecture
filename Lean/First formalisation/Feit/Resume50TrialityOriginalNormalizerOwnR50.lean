import Feit.AxiomGate
import Feit.TrialityNontoralOriginalNormalizerMatchedR50

/-! First new-only original triality normalizer/order join audit. One stored
theorem, exact module gate/full inventory, one limited conclusion control
and qualified20k type report. Same original theta and finite fixed groups
are used. Earlier original pair, finite-order and invariance audits are
reused without replay; actual geometric/order/series applications and the
whole triality hold remain separate. Exact parent must pass first. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.TrialityNontoralOriginalNormalizerMatchedR50.original_nontoral_from_normalizer_and_orders] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityNontoralOriginalNormalizerMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralOriginalNormalizerMatchedR50.original_nontoral_from_normalizer_and_orders
feit_report_type Feit.TrialityNontoralOriginalNormalizerMatchedR50.original_nontoral_from_normalizer_and_orders

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityNontoralOriginalNormalizerMatchedR50] do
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
