import Feit.AxiomGate
import Feit.EvenDOriginalGraphCocharacterR49
import Feit.EvenDOriginalGraphStableLeviR49

/-! Two new graph-cocharacter joins only. Original rational torus, graph and
parabolic source applicability and finite properness remain explicit. Three
selected values, two gates/inventories/limited controls/qualified reports;
no prior torus/root audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalGraphCocharacterR49.signChange,
    `Feit.EvenDOriginalGraphCocharacterR49.original_graph_fixed_cocharacter,
    `Feit.EvenDOriginalGraphStableLeviR49.original_graph_stable_same_Levi] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalGraphCocharacterR49
feit_assert_module_axioms Feit.EvenDOriginalGraphStableLeviR49
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphCocharacterR49.original_graph_fixed_cocharacter
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphStableLeviR49.original_graph_stable_same_Levi
feit_report_type Feit.EvenDOriginalGraphCocharacterR49.original_graph_fixed_cocharacter
feit_report_type Feit.EvenDOriginalGraphStableLeviR49.original_graph_stable_same_Levi

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalGraphCocharacterR49,
    `Feit.EvenDOriginalGraphStableLeviR49] do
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
