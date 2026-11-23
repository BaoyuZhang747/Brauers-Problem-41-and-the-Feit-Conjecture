import Feit.AxiomGate
import Feit.E6OriginalFullSplitMatchedR45

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Three NEW mathematical modules only: the corrected actual quadratic
caller, full-stabilizer bridge and same-upper original full split consumer.
Three selected serialized type/value checks and module inventories, three
limited direct-conclusion diagnostics and two qualified type reports.
No historical module audit is repeated. Deep-term display elisions and exact
original source applicability remain separate from these native controls. -/
run_cmd do
  for declaration in #[`Feit.E6ActualQuadraticMatchedR44.actual_quadratic_matched, `Feit.E6SameUpperFullActorR44.exists_full_actor, `Feit.E6OriginalFullSplitMatchedR45.original_split_full_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ActualQuadraticMatchedR44
feit_assert_module_axioms Feit.E6SameUpperFullActorR44
feit_assert_module_axioms Feit.E6OriginalFullSplitMatchedR45
feit_assert_no_direct_conclusion_hypothesis Feit.E6ActualQuadraticMatchedR44.actual_quadratic_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6SameUpperFullActorR44.exists_full_actor
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalFullSplitMatchedR45.original_split_full_matched
feit_report_type Feit.E6SameUpperFullActorR44.exists_full_actor
feit_report_type Feit.E6OriginalFullSplitMatchedR45.original_split_full_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ActualQuadraticMatchedR44, `Feit.E6SameUpperFullActorR44, `Feit.E6OriginalFullSplitMatchedR45] do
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
