import Feit.AxiomGate
import Feit.E7OrderFourOriginalSimpleFaithfulnessR50
import Feit.E7OrderFourOriginalUniformSourceR50
import Feit.E7OrderFourOriginalComponentProjectionR50

/-! First new-only audit of the original order-four simple-faithfulness
and same-J uniform/component-input consumers. Ten stored values (two
structural definitions), two source types, three exact module gates and
inventories, eight limited direct controls and twelve bounded type reports. Original E7, A3-product, Jordan and component source
applications remain separate. No earlier R3/R36/R46 audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7OrderFourOriginalSimpleFaithfulnessR50.original_twisted_faithful,
      `Feit.E7OrderFourOriginalUniformSourceR50.original_selected_label,
      `Feit.E7OrderFourOriginalUniformSourceR50.original_field_label,
      `Feit.E7OrderFourOriginalUniformSourceR50.original_selected_projection,
      `Feit.E7OrderFourOriginalUniformSourceR50.original_field_projection,
      `Feit.E7OrderFourOriginalComponentProjectionR50.splitRow,
      `Feit.E7OrderFourOriginalComponentProjectionR50.swapCoordinates,
      `Feit.E7OrderFourOriginalComponentProjectionR50.splitRow_swap,
      `Feit.E7OrderFourOriginalComponentProjectionR50.original_split_component_projection,
      `Feit.E7OrderFourOriginalComponentProjectionR50.original_twisted_component_label] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
  for declaration in #[`Feit.E7OrderFourOriginalUniformSourceR50.Source,
      `Feit.E7OrderFourOriginalUniformSourceR50.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_STRUCTURAL_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderFourOriginalSimpleFaithfulnessR50
feit_assert_module_axioms Feit.E7OrderFourOriginalUniformSourceR50
feit_assert_module_axioms Feit.E7OrderFourOriginalComponentProjectionR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalSimpleFaithfulnessR50.original_twisted_faithful
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformSourceR50.original_selected_label
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformSourceR50.original_field_label
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformSourceR50.original_selected_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformSourceR50.original_field_projection
feit_report_type Feit.E7OrderFourOriginalSimpleFaithfulnessR50.original_twisted_faithful
feit_report_type Feit.E7OrderFourOriginalUniformSourceR50.original_selected_label
feit_report_type Feit.E7OrderFourOriginalUniformSourceR50.original_field_label
feit_report_type Feit.E7OrderFourOriginalUniformSourceR50.original_selected_projection
feit_report_type Feit.E7OrderFourOriginalUniformSourceR50.original_field_projection
feit_report_type Feit.E7OrderFourOriginalUniformSourceR50.Source
feit_report_type Feit.E7OrderFourOriginalUniformSourceR50.Source.mk
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalComponentProjectionR50.splitRow_swap
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalComponentProjectionR50.original_split_component_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalComponentProjectionR50.original_twisted_component_label
feit_report_type Feit.E7OrderFourOriginalComponentProjectionR50.splitRow
feit_report_type Feit.E7OrderFourOriginalComponentProjectionR50.swapCoordinates
feit_report_type Feit.E7OrderFourOriginalComponentProjectionR50.splitRow_swap
feit_report_type Feit.E7OrderFourOriginalComponentProjectionR50.original_split_component_projection
feit_report_type Feit.E7OrderFourOriginalComponentProjectionR50.original_twisted_component_label

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderFourOriginalSimpleFaithfulnessR50,
      `Feit.E7OrderFourOriginalUniformSourceR50,
      `Feit.E7OrderFourOriginalComponentProjectionR50] do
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
