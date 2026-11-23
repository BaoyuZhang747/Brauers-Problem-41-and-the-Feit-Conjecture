import Feit.AxiomGate
import Feit.E7OrderSixOriginalRationalUpperR49
import Feit.E7OrderSixOriginalExchangedParentR49
import Feit.E7OrderSixParentTwistR49
import Feit.E7OrderSixOriginalMixedUpperR49
import Feit.E7OrderSixCoefficientSignR49

/-! Five new original mixed-upper source modules only. Nine selected serialized
values, nine limited direct controls, five gates/inventories and five bounded
qualified type reports. Same-parent/source applicability and the final mixed
lower/common return remain separate. Printed elisions remain qualified.
No R48 proof/audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7OrderSixOriginalRationalUpperR49.original_rational_nine_upper_extensions,
    `Feit.E7OrderSixOriginalExchangedParentR49.original_field_exchanges_parent,
    `Feit.E7OrderSixOriginalExchangedParentR49.original_parent_not_fixed,
    `Feit.E7OrderSixOriginalExchangedParentR49.original_descended_parent_not_fixed,
    `Feit.E7OrderSixParentTwistR49.original_parent_twist,
    `Feit.E7OrderSixOriginalMixedUpperR49.original_mixed_nine_upper_and_twist,
    `Feit.E7OrderSixCoefficientSignR49.original_quotient_sign,
    `Feit.E7OrderSixCoefficientSignR49.original_coefficient_sign,
    `Feit.E7OrderSixCoefficientSignR49.original_coefficient_sign_model] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
feit_assert_module_axioms Feit.E7OrderSixOriginalRationalUpperR49
feit_assert_module_axioms Feit.E7OrderSixOriginalExchangedParentR49
feit_assert_module_axioms Feit.E7OrderSixParentTwistR49
feit_assert_module_axioms Feit.E7OrderSixOriginalMixedUpperR49
feit_assert_module_axioms Feit.E7OrderSixCoefficientSignR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRationalUpperR49.original_rational_nine_upper_extensions
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalExchangedParentR49.original_field_exchanges_parent
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalExchangedParentR49.original_parent_not_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalExchangedParentR49.original_descended_parent_not_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixParentTwistR49.original_parent_twist
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalMixedUpperR49.original_mixed_nine_upper_and_twist
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixCoefficientSignR49.original_quotient_sign
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixCoefficientSignR49.original_coefficient_sign
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixCoefficientSignR49.original_coefficient_sign_model
feit_report_type Feit.E7OrderSixOriginalRationalUpperR49.original_rational_nine_upper_extensions
feit_report_type Feit.E7OrderSixOriginalExchangedParentR49.original_descended_parent_not_fixed
feit_report_type Feit.E7OrderSixParentTwistR49.original_parent_twist
feit_report_type Feit.E7OrderSixOriginalMixedUpperR49.original_mixed_nine_upper_and_twist

feit_report_type Feit.E7OrderSixCoefficientSignR49.original_coefficient_sign_model

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E7OrderSixOriginalRationalUpperR49,
    `Feit.E7OrderSixOriginalExchangedParentR49,
    `Feit.E7OrderSixParentTwistR49,
    `Feit.E7OrderSixOriginalMixedUpperR49,
    `Feit.E7OrderSixCoefficientSignR49] do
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
