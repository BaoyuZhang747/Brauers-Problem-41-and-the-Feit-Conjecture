import Feit.AxiomGate
import Feit.E8CubicOriginalPrimaryTwistR51

/-! First new-only audit of the actual character twist and derived power-subgroup values.
Earlier scalar-cocycle, CRT and phase audits are retained without replay. Installation
requires the exact mathematical parent to have actually passed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalPrimaryTwistR51.exists_original_primary_twist,
    `Feit.E8CubicOriginalPrimaryTwistR51.values_on_power_subgroup_of_return] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalPrimaryTwistR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPrimaryTwistR51.exists_original_primary_twist
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPrimaryTwistR51.values_on_power_subgroup_of_return
feit_report_type Feit.E8CubicOriginalPrimaryTwistR51.exists_original_primary_twist
feit_report_type Feit.E8CubicOriginalPrimaryTwistR51.values_on_power_subgroup_of_return

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalPrimaryTwistR51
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
