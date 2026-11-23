import Feit.AxiomGate
import Feit.EvenDOriginalCyclicSymmetryR50
import Feit.EvenDOriginalGraphCyclicSymmetryR50

/-! New-only same original cyclic symmetry audit. Two serialized theorem
values/limited controls, two gates/inventories and two bounded type reports.
Original model/source applicability remains explicit; no previous averaging
or graph/rational cohort audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalCyclicSymmetryR50.original_cyclic_rational_odd_symmetry,
    `Feit.EvenDOriginalGraphCyclicSymmetryR50.original_graph_class_cyclic_odd_symmetry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalCyclicSymmetryR50
feit_assert_module_axioms Feit.EvenDOriginalGraphCyclicSymmetryR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCyclicSymmetryR50.original_cyclic_rational_odd_symmetry
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphCyclicSymmetryR50.original_graph_class_cyclic_odd_symmetry
feit_report_type Feit.EvenDOriginalCyclicSymmetryR50.original_cyclic_rational_odd_symmetry
feit_report_type Feit.EvenDOriginalGraphCyclicSymmetryR50.original_graph_class_cyclic_odd_symmetry

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalCyclicSymmetryR50,
    `Feit.EvenDOriginalGraphCyclicSymmetryR50] do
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
