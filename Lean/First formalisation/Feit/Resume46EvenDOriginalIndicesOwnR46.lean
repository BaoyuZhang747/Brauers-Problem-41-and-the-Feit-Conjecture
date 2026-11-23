import Feit.AxiomGate
import Feit.EvenDOriginalActorIndicesR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! One new original full-triality actor-index module only. Two proposition
controls, three serialized expression/axiom checks and qualified type report.
The projection is data and is excluded from the proposition heuristic.
No prior successful audit is replayed. Structural controls do not certify
original source applicability; printed deep terms may be elided. -/

run_cmd do
  for declaration in #[`Feit.EvenDOriginalActorIndicesR46.original_graph_surjective, `Feit.EvenDOriginalActorIndicesR46.original_actor_indices, `Feit.EvenDOriginalActorIndicesR46.graphProjection] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalActorIndicesR46
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalActorIndicesR46.original_graph_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalActorIndicesR46.original_actor_indices
feit_report_type Feit.EvenDOriginalActorIndicesR46.original_actor_indices

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalActorIndicesR46] do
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
