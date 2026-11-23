import Feit.AxiomGate
import Feit.E6O7OriginalOperatorActionsR48
import Feit.E6O8OriginalSourceConclusionR48

/-! Focused first audit of the two new original ordinary-operator modules.
The original source equations replace actor-coordinate assumptions; the
same final original matched conclusion is retained. Existing lower-series,
normal embedding and source-operator proofs are reused without replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6O7OriginalOperatorActionsR48.original_covariance,
      `Feit.E6O7OriginalOperatorActionsR48.original_galois,
      `Feit.E6O8OriginalSourceConclusionR48.exists_original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6O7OriginalOperatorActionsR48
feit_assert_module_axioms Feit.E6O8OriginalSourceConclusionR48
feit_assert_no_direct_conclusion_hypothesis Feit.E6O7OriginalOperatorActionsR48.original_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E6O7OriginalOperatorActionsR48.original_galois
feit_assert_no_direct_conclusion_hypothesis Feit.E6O8OriginalSourceConclusionR48.exists_original_realization
feit_report_type Feit.E6O7OriginalOperatorActionsR48.original_covariance
feit_report_type Feit.E6O7OriginalOperatorActionsR48.original_galois
feit_report_type Feit.E6O8OriginalSourceConclusionR48.exists_original_realization
#print Feit.E6O7OriginalOperatorActionsR48.original_covariance
#print Feit.E6O7OriginalOperatorActionsR48.original_galois

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6O7OriginalOperatorActionsR48,
      `Feit.E6O8OriginalSourceConclusionR48] do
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
