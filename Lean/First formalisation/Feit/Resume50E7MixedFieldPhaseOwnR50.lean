import Feit.AxiomGate
import Feit.E7MixedOriginalFieldPhaseR50

/-! New-only internal field-bound/phase interface audit. Four serialized theorem
values and limited controls, one gate/inventory and four qualified20k types.
This interface supplies the later same-object original assembly; it does not
prove exact Q(sqrt3), original packet applicability or a whole manuscript row. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7MixedOriginalFieldPhaseR50.twelfth_field_le_construction,
    `Feit.E7MixedOriginalFieldPhaseR50.sqrt_three_field_le_construction,
    `Feit.E7MixedOriginalFieldPhaseR50.original_irr_field_inputs_of_le,
    `Feit.E7MixedOriginalFieldPhaseR50.exists_original_phase_of_field_bound] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalFieldPhaseR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFieldPhaseR50.twelfth_field_le_construction
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFieldPhaseR50.sqrt_three_field_le_construction
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFieldPhaseR50.original_irr_field_inputs_of_le
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFieldPhaseR50.exists_original_phase_of_field_bound
feit_report_type Feit.E7MixedOriginalFieldPhaseR50.twelfth_field_le_construction
feit_report_type Feit.E7MixedOriginalFieldPhaseR50.sqrt_three_field_le_construction
feit_report_type Feit.E7MixedOriginalFieldPhaseR50.original_irr_field_inputs_of_le
feit_report_type Feit.E7MixedOriginalFieldPhaseR50.exists_original_phase_of_field_bound

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalFieldPhaseR50] do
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
