import Feit.AxiomGate
import Feit.E8CubicOriginalIntegralNormR51

/-! First new-only audit of the original eta norm scalar deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E8CubicOriginalIntegralNormR51.original_cubic_root_norm,
      `Feit.E8CubicOriginalIntegralNormR51.original_primitive_cube_conjugate,
      `Feit.E8CubicOriginalIntegralNormR51.original_cube_root_action,
      `Feit.E8CubicOriginalIntegralNormR51.original_norm_fixed,
      `Feit.E8CubicOriginalIntegralNormR51.original_integral_norm_nat] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalIntegralNormR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalIntegralNormR51.original_cubic_root_norm
feit_report_type Feit.E8CubicOriginalIntegralNormR51.original_cubic_root_norm
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalIntegralNormR51.original_primitive_cube_conjugate
feit_report_type Feit.E8CubicOriginalIntegralNormR51.original_primitive_cube_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalIntegralNormR51.original_cube_root_action
feit_report_type Feit.E8CubicOriginalIntegralNormR51.original_cube_root_action
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalIntegralNormR51.original_norm_fixed
feit_report_type Feit.E8CubicOriginalIntegralNormR51.original_norm_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalIntegralNormR51.original_integral_norm_nat
feit_report_type Feit.E8CubicOriginalIntegralNormR51.original_integral_norm_nat
#print Feit.E8CubicOriginalIntegralNormR51.original_norm_fixed
#print Feit.E8CubicOriginalIntegralNormR51.original_integral_norm_nat

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalIntegralNormR51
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
