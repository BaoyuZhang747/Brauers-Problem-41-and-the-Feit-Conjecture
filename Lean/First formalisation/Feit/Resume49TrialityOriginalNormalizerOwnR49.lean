import Feit.AxiomGate
import Feit.TrialityOriginalNormalizerCoprimeR49

/-! First focused check of the original T1-to-T2 source caller. One selected
serialized value, one module gate/inventory, one limited direct-premise
control and bounded type report. The exact original lower identification,
finite properness and compact-support source interpretation remain explicit.
No retained T1/T2 producer or earlier full-wrapper audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityOriginalNormalizerCoprimeR49.original_coprime_from_theta_normalizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalNormalizerCoprimeR49
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalizerCoprimeR49.original_coprime_from_theta_normalizer
feit_report_type Feit.TrialityOriginalNormalizerCoprimeR49.original_coprime_from_theta_normalizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalNormalizerCoprimeR49] do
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
