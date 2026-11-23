import Feit.AxiomGate
import Feit.TrialityToralRawOriginalConclusionR45

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! One NEW raw original T2-to-T5 consumer only. One selected serialized
value, module gate, limited direct-conclusion check, qualified type report
and module inventory. Retained producer/join audits are not repeated.
Original geometry/source applicability is separate. -/
run_cmd do
  for declaration in #[`Feit.TrialityToralRawOriginalConclusionR45.original_toral_conclusion_from_raw] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityToralRawOriginalConclusionR45
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityToralRawOriginalConclusionR45.original_toral_conclusion_from_raw
feit_report_type Feit.TrialityToralRawOriginalConclusionR45.original_toral_conclusion_from_raw

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityToralRawOriginalConclusionR45] do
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
