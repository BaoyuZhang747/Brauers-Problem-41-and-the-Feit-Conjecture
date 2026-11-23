import Feit.AxiomGate
import Feit.TrialityOriginalNormalizedCoprimeR49

/-! New-only exact normalized-word consumer audit. Two stored values include
the selected corrected_upper definition and final original matched theorem.
Dm is indexed by that exact chosen word; no universal stronger source or
independent normalization outcome is supplied. Original finite-model/Lang,
coordinate, finite-Levi and finite-properness applications remain separate.
Earlier normalization and full-original audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityOriginalNormalizedCoprimeR49.corrected_upper,
    `Feit.TrialityOriginalNormalizedCoprimeR49.original_normalized_coprime] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalNormalizedCoprimeR49
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalizedCoprimeR49.original_normalized_coprime
feit_report_type Feit.TrialityOriginalNormalizedCoprimeR49.corrected_upper
feit_report_type Feit.TrialityOriginalNormalizedCoprimeR49.original_normalized_coprime

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalNormalizedCoprimeR49] do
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
