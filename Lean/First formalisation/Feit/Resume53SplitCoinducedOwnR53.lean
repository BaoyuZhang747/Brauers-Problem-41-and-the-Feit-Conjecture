import Feit.AxiomGate
import Feit.SplitCoinducedScalarR53
import Feit.SplitCoinducedReturnR53
import Feit.SplitCoinducedCoefficientR53

/-! First new-only audit of the arbitrary scalar, return, and coefficient
adapters. Exact passed parents are required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.SplitCoinducedScalarR53.upper,
      `Feit.SplitCoinducedScalarR53.upper_value,
      `Feit.SplitCoinducedScalarR53.upper_right,
      `Feit.SplitCoinducedScalarR53.upper_one,
      `Feit.SplitCoinducedScalarR53.upper_normal_value,
      `Feit.SplitCoinducedScalarR53.upper_scalar_value,
      `Feit.SplitCoinducedScalarR53.reverse_forward_value,
      `Feit.SplitCoinducedScalarR53.upper_factor,
      `Feit.SplitCoinducedScalarR53.upper_bijective,
      `Feit.SplitCoinducedReturnR53.inverse_root_power_normalizes,
      `Feit.SplitCoinducedReturnR53.inverse_root_power_return,
      `Feit.SplitCoinducedReturnR53.parity_return_scalar,
      `Feit.SplitCoinducedReturnR53.upperRaw,
      `Feit.SplitCoinducedReturnR53.upperRaw_return,
      `Feit.SplitCoinducedReturnR53.upper_return,
      `Feit.SplitCoinducedReturnR53.matched_return,
      `Feit.SplitCoinducedCoefficientR53.raw_upper_embed,
      `Feit.SplitCoinducedCoefficientR53.upper_embed,
      `Feit.SplitCoinducedCoefficientR53.upper_factor,
      `Feit.SplitCoinducedCoefficientR53.upper_bijective] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.SplitCoinducedScalarR53
feit_assert_module_axioms Feit.SplitCoinducedReturnR53
feit_assert_module_axioms Feit.SplitCoinducedCoefficientR53
feit_report_type Feit.SplitCoinducedScalarR53.upper
feit_report_type Feit.SplitCoinducedScalarR53.upper_value
feit_report_type Feit.SplitCoinducedScalarR53.upper_right
feit_report_type Feit.SplitCoinducedScalarR53.upper_one
feit_report_type Feit.SplitCoinducedScalarR53.upper_normal_value
feit_report_type Feit.SplitCoinducedScalarR53.upper_scalar_value
feit_report_type Feit.SplitCoinducedScalarR53.reverse_forward_value
feit_report_type Feit.SplitCoinducedScalarR53.upper_factor
feit_report_type Feit.SplitCoinducedScalarR53.upper_bijective
feit_report_type Feit.SplitCoinducedReturnR53.inverse_root_power_normalizes
feit_report_type Feit.SplitCoinducedReturnR53.inverse_root_power_return
feit_report_type Feit.SplitCoinducedReturnR53.parity_return_scalar
feit_report_type Feit.SplitCoinducedReturnR53.upperRaw
feit_report_type Feit.SplitCoinducedReturnR53.upperRaw_return
feit_report_type Feit.SplitCoinducedReturnR53.upper_return
feit_report_type Feit.SplitCoinducedReturnR53.matched_return
feit_report_type Feit.SplitCoinducedCoefficientR53.raw_upper_embed
feit_report_type Feit.SplitCoinducedCoefficientR53.upper_embed
feit_report_type Feit.SplitCoinducedCoefficientR53.upper_factor
feit_report_type Feit.SplitCoinducedCoefficientR53.upper_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedScalarR53.upper_value
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedScalarR53.upper_right
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedScalarR53.upper_one
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedScalarR53.upper_normal_value
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedScalarR53.upper_scalar_value
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedScalarR53.reverse_forward_value
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedScalarR53.upper_factor
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedScalarR53.upper_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedReturnR53.inverse_root_power_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedReturnR53.inverse_root_power_return
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedReturnR53.parity_return_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedReturnR53.upperRaw_return
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedReturnR53.upper_return
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedReturnR53.matched_return
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedCoefficientR53.raw_upper_embed
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedCoefficientR53.upper_embed
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedCoefficientR53.upper_factor
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCoinducedCoefficientR53.upper_bijective

#print Feit.SplitCoinducedScalarR53.upper
#print Feit.SplitCoinducedScalarR53.upper_value
#print Feit.SplitCoinducedScalarR53.upper_right
#print Feit.SplitCoinducedScalarR53.upper_one
#print Feit.SplitCoinducedScalarR53.upper_normal_value
#print Feit.SplitCoinducedScalarR53.upper_scalar_value
#print Feit.SplitCoinducedScalarR53.reverse_forward_value
#print Feit.SplitCoinducedScalarR53.upper_factor
#print Feit.SplitCoinducedScalarR53.upper_bijective
#print Feit.SplitCoinducedReturnR53.inverse_root_power_normalizes
#print Feit.SplitCoinducedReturnR53.inverse_root_power_return
#print Feit.SplitCoinducedReturnR53.parity_return_scalar
#print Feit.SplitCoinducedReturnR53.upperRaw
#print Feit.SplitCoinducedReturnR53.upperRaw_return
#print Feit.SplitCoinducedReturnR53.upper_return
#print Feit.SplitCoinducedReturnR53.matched_return
#print Feit.SplitCoinducedCoefficientR53.raw_upper_embed
#print Feit.SplitCoinducedCoefficientR53.upper_embed
#print Feit.SplitCoinducedCoefficientR53.upper_factor
#print Feit.SplitCoinducedCoefficientR53.upper_bijective

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.SplitCoinducedScalarR53, `Feit.SplitCoinducedReturnR53, `Feit.SplitCoinducedCoefficientR53] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"
