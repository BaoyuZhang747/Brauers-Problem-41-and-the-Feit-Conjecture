import Feit.AxiomGate
import Feit.E8NonsplitOriginalRootCoordinatesR51

/-! First focused stored-value/type/axiom audit of the original nonsplit
Bourbaki node-seven coordinates and longest-element action. Earlier lattice/real-odd audits are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8NonsplitOriginalRootCoordinatesR51.original_node_seven_pairings,
      `Feit.E8NonsplitOriginalRootCoordinatesR51.original_longest_on_E7,
      `Feit.E8NonsplitOriginalRootCoordinatesR51.original_parameter_and_A2_action] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8NonsplitOriginalRootCoordinatesR51

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8NonsplitOriginalRootCoordinatesR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName}: {declaration} kind={kind}"

feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalRootCoordinatesR51.original_node_seven_pairings
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalRootCoordinatesR51.original_longest_on_E7
feit_report_type Feit.E8NonsplitOriginalRootCoordinatesR51.original_node_seven_pairings
feit_report_type Feit.E8NonsplitOriginalRootCoordinatesR51.original_longest_on_E7
set_option pp.proofs true in
#print Feit.E8NonsplitOriginalRootCoordinatesR51.original_node_seven_pairings
set_option pp.proofs true in
#print Feit.E8NonsplitOriginalRootCoordinatesR51.original_longest_on_E7

feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalRootCoordinatesR51.original_parameter_and_A2_action
feit_report_type Feit.E8NonsplitOriginalRootCoordinatesR51.original_parameter_and_A2_action
set_option pp.proofs true in
#print Feit.E8NonsplitOriginalRootCoordinatesR51.original_parameter_and_A2_action
