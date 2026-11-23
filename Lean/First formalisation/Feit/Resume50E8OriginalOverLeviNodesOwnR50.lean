import Feit.AxiomGate
import Feit.E8InvertedOriginalOverLeviNodesR50

/-! New-only finite original over-Levi checks. Exact D4/D5 node maps,
Cartan entries,one-node minimality and marked/affine value deductions only.
Relative distinguished-wall/table application remains an explicit source
obligation. No root foundations or earlier census audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8InvertedOriginalOverLeviNodesR50.d4,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d5Left,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d5Right,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d4_injective,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_injective,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d5Right_injective,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d4_cartan,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_cartan,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d5Right_cartan,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_nodes,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d5Right_nodes,
      `Feit.E8InvertedOriginalOverLeviNodesR50.one_node_minimal,
      `Feit.E8InvertedOriginalOverLeviNodesR50.original_d5_pairings,
      `Feit.E8InvertedOriginalOverLeviNodesR50.e6_overLevi_values,
      `Feit.E8InvertedOriginalOverLeviNodesR50.d5_overLevi_values,
      `Feit.E8InvertedOriginalOverLeviNodesR50.affine_value_one] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedOriginalOverLeviNodesR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.d4_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.d5Right_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.d4_cartan
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_cartan
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.d5Right_cartan
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_nodes
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.d5Right_nodes
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.one_node_minimal
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.original_d5_pairings
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.e6_overLevi_values
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.d5_overLevi_values
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOverLeviNodesR50.affine_value_one
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d4
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d5Left
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d5Right
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d4_injective
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_injective
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d5Right_injective
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d4_cartan
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_cartan
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d5Right_cartan
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_nodes
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d5Right_nodes
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.one_node_minimal
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.original_d5_pairings
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.e6_overLevi_values
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.d5_overLevi_values
feit_report_type Feit.E8InvertedOriginalOverLeviNodesR50.affine_value_one
#print Feit.E8InvertedOriginalOverLeviNodesR50.d5Left_cartan
#print Feit.E8InvertedOriginalOverLeviNodesR50.affine_value_one

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8InvertedOriginalOverLeviNodesR50] do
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
