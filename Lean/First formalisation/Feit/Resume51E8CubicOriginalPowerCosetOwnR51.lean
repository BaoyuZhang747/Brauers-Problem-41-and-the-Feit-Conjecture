import Feit.AxiomGate
import Feit.E8CubicOriginalPowerCosetOrderR51
import Feit.E8CubicOriginalPowerCosetNormR51

/-! First audit only of the five new original power-coset order and norm deductions.
Both exact actual mathematical parents are required before installation. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalPowerCosetOrderR51.original_power_coset_phase,
    `Feit.E8CubicOriginalPowerCosetOrderR51.original_three_phase_power_primitive,
    `Feit.E8CubicOriginalPowerCosetOrderR51.original_power_coset_order_bounds,
    `Feit.E8CubicOriginalPowerCosetNormR51.original_same_phase_norm_divisibility,
    `Feit.E8CubicOriginalPowerCosetNormR51.original_power_coset_norm_divisibility] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalPowerCosetOrderR51
feit_assert_module_axioms Feit.E8CubicOriginalPowerCosetNormR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPowerCosetOrderR51.original_power_coset_phase
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPowerCosetOrderR51.original_three_phase_power_primitive
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPowerCosetOrderR51.original_power_coset_order_bounds
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPowerCosetNormR51.original_same_phase_norm_divisibility
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPowerCosetNormR51.original_power_coset_norm_divisibility
feit_report_type Feit.E8CubicOriginalPowerCosetOrderR51.original_power_coset_phase
feit_report_type Feit.E8CubicOriginalPowerCosetOrderR51.original_three_phase_power_primitive
feit_report_type Feit.E8CubicOriginalPowerCosetOrderR51.original_power_coset_order_bounds
feit_report_type Feit.E8CubicOriginalPowerCosetNormR51.original_same_phase_norm_divisibility
feit_report_type Feit.E8CubicOriginalPowerCosetNormR51.original_power_coset_norm_divisibility

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8CubicOriginalPowerCosetOrderR51,
      `Feit.E8CubicOriginalPowerCosetNormR51] do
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
