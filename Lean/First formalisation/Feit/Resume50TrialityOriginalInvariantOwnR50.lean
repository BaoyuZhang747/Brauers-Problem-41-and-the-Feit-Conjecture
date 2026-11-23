import Feit.AxiomGate
import Feit.TrialityNontoralOriginalInvariantMatchedR50

/-! First new-only exact original T3 invariance audit. Three stored theorem
values, three limited direct-premise controls and bounded type reports,
one module axiom gate and full inventory. Same selected action and literal
lower coordinates derive the two primary invariance inputs. Actual original
field/properness/geometry/series applications remain separate. The passed
raw-skew and older selected-action audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityNontoralOriginalInvariantMatchedR50.original_upper_primary_invariant,
      `Feit.TrialityNontoralOriginalInvariantMatchedR50.original_lower_primary_invariant,
      `Feit.TrialityNontoralOriginalInvariantMatchedR50.original_nontoral_from_original_invariance] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityNontoralOriginalInvariantMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralOriginalInvariantMatchedR50.original_upper_primary_invariant
feit_report_type Feit.TrialityNontoralOriginalInvariantMatchedR50.original_upper_primary_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralOriginalInvariantMatchedR50.original_lower_primary_invariant
feit_report_type Feit.TrialityNontoralOriginalInvariantMatchedR50.original_lower_primary_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralOriginalInvariantMatchedR50.original_nontoral_from_original_invariance
feit_report_type Feit.TrialityNontoralOriginalInvariantMatchedR50.original_nontoral_from_original_invariance

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityNontoralOriginalInvariantMatchedR50] do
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
