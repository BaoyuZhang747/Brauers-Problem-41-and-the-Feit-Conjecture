import Feit.AxiomGate
import Feit.E8NonsplitOriginalLeviFieldR51

/-! First focused audit of canonical Levi covariance and actual inflation.
The one new definition and all six new theorems are inspected; no replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8NonsplitOriginalLeviFieldR51.original_projection_surjective,
      `Feit.E8NonsplitOriginalLeviFieldR51.inflated,
      `Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_values,
      `Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_field,
      `Feit.E8NonsplitOriginalLeviFieldR51.original_field_label,
      `Feit.E8NonsplitOriginalLeviFieldR51.original_levi_field_fixed,
      `Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_field_fixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8NonsplitOriginalLeviFieldR51

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8NonsplitOriginalLeviFieldR51] do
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

feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalLeviFieldR51.original_projection_surjective
feit_report_type Feit.E8NonsplitOriginalLeviFieldR51.original_projection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalLeviFieldR51.inflated
feit_report_type Feit.E8NonsplitOriginalLeviFieldR51.inflated
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_values
feit_report_type Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_values
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_field
feit_report_type Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_field
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalLeviFieldR51.original_field_label
feit_report_type Feit.E8NonsplitOriginalLeviFieldR51.original_field_label
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalLeviFieldR51.original_levi_field_fixed
feit_report_type Feit.E8NonsplitOriginalLeviFieldR51.original_levi_field_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_field_fixed
feit_report_type Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_field_fixed
set_option pp.proofs true in
#print Feit.E8NonsplitOriginalLeviFieldR51.original_levi_field_fixed
set_option pp.proofs true in
#print Feit.E8NonsplitOriginalLeviFieldR51.original_inflated_field_fixed
