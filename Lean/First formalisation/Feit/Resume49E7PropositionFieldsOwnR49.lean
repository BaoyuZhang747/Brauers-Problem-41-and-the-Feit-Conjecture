import Feit.AxiomGate
import Feit.E7MixedOriginalPropositionFieldsR49

/-! New-only audit of the two proposition-to-field-input endpoints.
Original proposition applicability remains separate. Printed types may be
elided at the bounded budget; serialized expressions are checked exactly. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E7MixedOriginalPropositionFieldsR49.original_field_inputs,
    `Feit.E7MixedOriginalPropositionFieldsR49.original_irr_field_inputs] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalPropositionFieldsR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPropositionFieldsR49.original_field_inputs
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPropositionFieldsR49.original_irr_field_inputs
feit_report_type Feit.E7MixedOriginalPropositionFieldsR49.original_irr_field_inputs

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E7MixedOriginalPropositionFieldsR49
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
