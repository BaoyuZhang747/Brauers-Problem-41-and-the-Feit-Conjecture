import Feit.AxiomGate
import Feit.E8CubicOriginalTorusCosetPowersR51

/-! First new-only audit of the original cubic literal torus-coset power and order deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E8CubicOriginalTorusCosetPowersR51.original_power_right,
      `Feit.E8CubicOriginalTorusCosetPowersR51.original_power_coset,
      `Feit.E8CubicOriginalTorusCosetPowersR51.original_norm_inl,
      `Feit.E8CubicOriginalTorusCosetPowersR51.original_torus_norm_power,
      `Feit.E8CubicOriginalTorusCosetPowersR51.original_quotient_order_dvd,
      `Feit.E8CubicOriginalTorusCosetPowersR51.original_torus_coset_order] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalTorusCosetPowersR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusCosetPowersR51.original_power_right
feit_report_type Feit.E8CubicOriginalTorusCosetPowersR51.original_power_right
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusCosetPowersR51.original_power_coset
feit_report_type Feit.E8CubicOriginalTorusCosetPowersR51.original_power_coset
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusCosetPowersR51.original_norm_inl
feit_report_type Feit.E8CubicOriginalTorusCosetPowersR51.original_norm_inl
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusCosetPowersR51.original_torus_norm_power
feit_report_type Feit.E8CubicOriginalTorusCosetPowersR51.original_torus_norm_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusCosetPowersR51.original_quotient_order_dvd
feit_report_type Feit.E8CubicOriginalTorusCosetPowersR51.original_quotient_order_dvd
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusCosetPowersR51.original_torus_coset_order
feit_report_type Feit.E8CubicOriginalTorusCosetPowersR51.original_torus_coset_order
#print Feit.E8CubicOriginalTorusCosetPowersR51.original_torus_coset_order

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalTorusCosetPowersR51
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
