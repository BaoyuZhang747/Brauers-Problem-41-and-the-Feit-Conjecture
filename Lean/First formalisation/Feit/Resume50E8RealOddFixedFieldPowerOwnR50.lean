import Feit.AxiomGate
import Feit.E8RealOddOriginalFixedFieldPowerR50

/-! First focused audit of the original fixed-model field power.
Three stored theorem values, controls and bounded type reports; one module
gate and complete inventory. The actual phi^f=conj(n) deduction preserves
the same finite inclusion and original negative fixed equation. No earlier
AutGeometry audit is replayed. Original source and whole scope remain separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8RealOddOriginalFixedFieldPowerR50.original_field_power_square,
    `Feit.E8RealOddOriginalFixedFieldPowerR50.original_fixed_model_power,
    `Feit.E8RealOddOriginalFixedFieldPowerR50.original_given_geometry_from_fixed_model] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalFixedFieldPowerR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalFixedFieldPowerR50.original_field_power_square
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalFixedFieldPowerR50.original_fixed_model_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalFixedFieldPowerR50.original_given_geometry_from_fixed_model
feit_report_type Feit.E8RealOddOriginalFixedFieldPowerR50.original_field_power_square
feit_report_type Feit.E8RealOddOriginalFixedFieldPowerR50.original_fixed_model_power
feit_report_type Feit.E8RealOddOriginalFixedFieldPowerR50.original_given_geometry_from_fixed_model

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8RealOddOriginalFixedFieldPowerR50] do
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
