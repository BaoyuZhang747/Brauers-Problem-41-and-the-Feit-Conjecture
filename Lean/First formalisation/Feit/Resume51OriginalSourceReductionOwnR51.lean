import Feit.AxiomGate
import Feit.OriginalSourceReductionR51

/-! First focused audit of the current source-only primitive/global endpoints.
Only five new exports are selected; retained proofs/audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.OriginalSourceReductionR51.original_primitive_field_descent,
    `Feit.OriginalSourceReductionR51.SourceSectionClass,
    `Feit.OriginalSourceReductionR51.source_section_class_closed_under_subgroups,
    `Feit.OriginalSourceReductionR51.original_primitive_descent_for_source_class,
    `Feit.OriginalSourceReductionR51.original_global_element_order] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OriginalSourceReductionR51
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalSourceReductionR51.original_primitive_field_descent
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalSourceReductionR51.source_section_class_closed_under_subgroups
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalSourceReductionR51.original_primitive_descent_for_source_class
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalSourceReductionR51.original_global_element_order
feit_report_type Feit.OriginalSourceReductionR51.original_primitive_field_descent
feit_report_type Feit.OriginalSourceReductionR51.SourceSectionClass
feit_report_type Feit.OriginalSourceReductionR51.source_section_class_closed_under_subgroups
feit_report_type Feit.OriginalSourceReductionR51.original_primitive_descent_for_source_class
feit_report_type Feit.OriginalSourceReductionR51.original_global_element_order

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OriginalSourceReductionR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
