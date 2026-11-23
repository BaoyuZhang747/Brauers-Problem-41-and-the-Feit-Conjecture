import Feit.AxiomGate
import Feit.E6SplitOriginalPeriodsR45
import Feit.E6CyclicCentreCoverActorR45
import Feit.E6OriginalSplitAllCoversR45

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Three additional NEW application modules only: the canonical split actor
periods, the actual cyclic-centre quotient lift and their original split caller.
Six selected serialized values, five limited direct-conclusion checks, three
qualified reports and three module inventories. The prior full-split audit is reused, never replayed.
Precise structural source applicability remains separate. -/
run_cmd do
  for declaration in #[`Feit.E6SplitOriginalPeriodsR45.originalLowerSource,
    `Feit.E6CyclicCentreCoverActorR45.central_kernel_characteristic,
    `Feit.E6CyclicCentreCoverActorR45.kernel_stabilizer_top,
    `Feit.E6CyclicCentreCoverActorR45.lift_projection,
    `Feit.E6CyclicCentreCoverActorR45.exists_full_actor,
    `Feit.E6OriginalSplitAllCoversR45.original_split_all_covers] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6SplitOriginalPeriodsR45
feit_assert_module_axioms Feit.E6CyclicCentreCoverActorR45
feit_assert_module_axioms Feit.E6OriginalSplitAllCoversR45
feit_assert_no_direct_conclusion_hypothesis Feit.E6CyclicCentreCoverActorR45.central_kernel_characteristic
feit_assert_no_direct_conclusion_hypothesis Feit.E6CyclicCentreCoverActorR45.kernel_stabilizer_top
feit_assert_no_direct_conclusion_hypothesis Feit.E6CyclicCentreCoverActorR45.lift_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E6CyclicCentreCoverActorR45.exists_full_actor
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalSplitAllCoversR45.original_split_all_covers
feit_report_type Feit.E6SplitOriginalPeriodsR45.originalLowerSource
feit_report_type Feit.E6CyclicCentreCoverActorR45.exists_full_actor
feit_report_type Feit.E6OriginalSplitAllCoversR45.original_split_all_covers

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6SplitOriginalPeriodsR45, `Feit.E6CyclicCentreCoverActorR45,
    `Feit.E6OriginalSplitAllCoversR45] do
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
