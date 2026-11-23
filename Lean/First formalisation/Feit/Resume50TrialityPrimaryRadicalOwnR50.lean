import Feit.AxiomGate
import Feit.TrialityOriginalPrimaryRadicalR50

/-! First new-only T3 stable-radical selection audit. The actual primary
quotient and action descent are native; the SAME rotated parabolic model,
chamber-count interpretation and radical covariance remain source applications.
No prior p-group, quotient or even-D radical proof audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalPrimaryRadicalR50.original_stable_parabolic,
      `Feit.TrialityOriginalPrimaryRadicalR50.original_stable_radical] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalPrimaryRadicalR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryRadicalR50.original_stable_parabolic
feit_report_type Feit.TrialityOriginalPrimaryRadicalR50.original_stable_parabolic
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryRadicalR50.original_stable_radical
feit_report_type Feit.TrialityOriginalPrimaryRadicalR50.original_stable_radical

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalPrimaryRadicalR50] do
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
