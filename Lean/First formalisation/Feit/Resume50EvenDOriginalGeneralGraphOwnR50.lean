import Feit.AxiomGate
import Feit.EvenDOriginalGeneralGraphWordR50

/-! First new-only audit of the arbitrary finite graph-group Case1 adapter.
Two stored theorem values/limited controls/qualified20k reports, one complete
module gate/inventory. Exact mathematical parent must actually pass first.
Original graph/field/point/source applicability remains explicit. Older C2
and twisted adapters are not replayed; whole even-D promotion remains held. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalGeneralGraphWordR50.original_graph_field_generator,
    `Feit.EvenDOriginalGeneralGraphWordR50.original_general_graph_root_word] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalGeneralGraphWordR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGeneralGraphWordR50.original_graph_field_generator
feit_report_type Feit.EvenDOriginalGeneralGraphWordR50.original_graph_field_generator
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGeneralGraphWordR50.original_general_graph_root_word
feit_report_type Feit.EvenDOriginalGeneralGraphWordR50.original_general_graph_root_word

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalGeneralGraphWordR50] do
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
