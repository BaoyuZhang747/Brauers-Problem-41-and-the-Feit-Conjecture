import Feit.AxiomGate
import Feit.E7MixedUpperLinearizationR49

/-! First focused audit of the two new mixed upper modules only.
The R48 scalar/cocycle proofs and their separate audits are reused.
Original source covariance/quotient interpretation remain explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedUpperProjectiveR49.generator_pow,
      `Feit.E7MixedUpperProjectiveR49.power_covariance,
      `Feit.E7MixedUpperProjectiveR49.upperMatrix,
      `Feit.E7MixedUpperProjectiveR49.upperMatrix_one,
      `Feit.E7MixedUpperProjectiveR49.upperMatrix_normal,
      `Feit.E7MixedUpperProjectiveR49.upperMatrix_mul,
      `Feit.E7MixedUpperLinearizationR49.signGenerator_square,
      `Feit.E7MixedUpperLinearizationR49.signHom_generator,
      `Feit.E7MixedUpperLinearizationR49.finiteCocycle,
      `Feit.E7MixedUpperLinearizationR49.finiteCocycle_value,
      `Feit.E7MixedUpperLinearizationR49.same_original_upper_factor,
      `Feit.E7MixedUpperLinearizationR49.original_upper_factor_law,
      `Feit.E7MixedUpperLinearizationR49.originalUpper,
      `Feit.E7MixedUpperLinearizationR49.originalUpper_normal,
      `Feit.E7MixedUpperLinearizationR49.originalUpper_central] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedUpperProjectiveR49
feit_assert_module_axioms Feit.E7MixedUpperLinearizationR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedUpperProjectiveR49.power_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedUpperProjectiveR49.upperMatrix_mul
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedUpperLinearizationR49.original_upper_factor_law
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedUpperLinearizationR49.originalUpper_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedUpperLinearizationR49.originalUpper_central
feit_report_type Feit.E7MixedUpperProjectiveR49.power_covariance
feit_report_type Feit.E7MixedUpperProjectiveR49.upperMatrix_mul
feit_report_type Feit.E7MixedUpperLinearizationR49.original_upper_factor_law
feit_report_type Feit.E7MixedUpperLinearizationR49.originalUpper_normal
feit_report_type Feit.E7MixedUpperLinearizationR49.originalUpper_central
#print Feit.E7MixedUpperProjectiveR49.upperMatrix_mul
#print Feit.E7MixedUpperLinearizationR49.originalUpper

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedUpperProjectiveR49, `Feit.E7MixedUpperLinearizationR49] do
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
