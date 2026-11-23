import Feit.AxiomGate
import Feit.E6O8PositiveTraceReuseR48
import Feit.E6O8CyclicGraphConclusionR46
import Feit.E6O8RegularPairConclusionR46

/-! First focused audit of the exacttrace alias and two new original
cyclic-graph/regular-Levi specializations. Retained parents and their old
audits are reused. Limited directpremise controls do not establish source
input inhabitation or full manuscript coverage. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E6O8PositiveTraceReuseR48.normalTrace,
      `Feit.E6O8CyclicGraphConclusionR46.exists_original_realization,
      `Feit.E6O8RegularPairConclusionR46.exists_original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6O8PositiveTraceReuseR48
feit_assert_module_axioms Feit.E6O8CyclicGraphConclusionR46
feit_assert_module_axioms Feit.E6O8RegularPairConclusionR46
feit_assert_no_direct_conclusion_hypothesis Feit.E6O8CyclicGraphConclusionR46.exists_original_realization
feit_assert_no_direct_conclusion_hypothesis Feit.E6O8RegularPairConclusionR46.exists_original_realization
feit_report_type Feit.E6O8CyclicGraphConclusionR46.exists_original_realization
feit_report_type Feit.E6O8RegularPairConclusionR46.exists_original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6O8PositiveTraceReuseR48,
      `Feit.E6O8CyclicGraphConclusionR46, `Feit.E6O8RegularPairConclusionR46] do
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
