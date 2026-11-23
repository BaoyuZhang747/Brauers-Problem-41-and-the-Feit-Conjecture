import Feit.AxiomGate
import Feit.EvenDOriginalOneGraphLeviR48
import Feit.EvenDOriginalOneGraphSelectedLeviR48

/-! New-only nonsplit one-graph original-Levi audit. Three selected values,
two limited direct controls, two module gates/inventories, two qualified
type reports. Raw source applicability remains separate; printed elisions
remain qualified. No earlier audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalOneGraphLeviR48.fullPreimageEquiv,
    `Feit.EvenDOriginalOneGraphLeviR48.original_one_graph_full_stabilizer_Levi,
    `Feit.EvenDOriginalOneGraphSelectedLeviR48.original_one_graph_selected_Levi] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.EvenDOriginalOneGraphLeviR48
feit_assert_module_axioms Feit.EvenDOriginalOneGraphSelectedLeviR48
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalOneGraphLeviR48.original_one_graph_full_stabilizer_Levi
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalOneGraphSelectedLeviR48.original_one_graph_selected_Levi
feit_report_type Feit.EvenDOriginalOneGraphLeviR48.original_one_graph_full_stabilizer_Levi
feit_report_type Feit.EvenDOriginalOneGraphSelectedLeviR48.original_one_graph_selected_Levi

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.EvenDOriginalOneGraphLeviR48,
    `Feit.EvenDOriginalOneGraphSelectedLeviR48] do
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
