import Feit.AxiomGate
import Feit.TrialityA2OriginalPrimaryNormalizerR50

/-! First new-only normalizer connection audit. The primary phi^m membership
and final original-S realization are constructed from the same original D
and geometric stabilizer action. Exact geometric/covariance applications
remain separate. No primary data or earlier source audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityA2OriginalPrimaryNormalizerR50.original_primary_mem_normalizer,
      `Feit.TrialityA2OriginalPrimaryNormalizerR50.original_even_from_normalizer_geometry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityA2OriginalPrimaryNormalizerR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalPrimaryNormalizerR50.original_primary_mem_normalizer
feit_report_type Feit.TrialityA2OriginalPrimaryNormalizerR50.original_primary_mem_normalizer
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalPrimaryNormalizerR50.original_even_from_normalizer_geometry
feit_report_type Feit.TrialityA2OriginalPrimaryNormalizerR50.original_even_from_normalizer_geometry

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityA2OriginalPrimaryNormalizerR50] do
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
