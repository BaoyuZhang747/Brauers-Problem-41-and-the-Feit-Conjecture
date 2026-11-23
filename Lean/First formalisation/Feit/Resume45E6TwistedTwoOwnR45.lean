import Feit.AxiomGate
import Feit.E6TwistedTwoDegreeFixedR45
import Feit.E6TwistedTwoCommonReturnR45
import Feit.E6TwistedTwoOriginalMatchedR45

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Three new original twisted E6 Step4 modules only. Seven serialized
type/value and limited direct-premise controls, three qualified type reports
and three module inventories. Original source applicability is separate.
The output lower is rational and may be nonlinear. No prior audit replay. -/

run_cmd do
  for declaration in #[`Feit.E6TwistedTwoDegreeFixedR45.left_eq_of_sum_and_degree, `Feit.E6TwistedTwoDegreeFixedR45.domain_fixed, `Feit.E6TwistedTwoDegreeFixedR45.coefficient_fixed, `Feit.E6TwistedTwoDegreeFixedR45.induced_two_coefficient_fixed, `Feit.E6TwistedTwoDegreeFixedR45.induced_two_rational, `Feit.E6TwistedTwoCommonReturnR45.exists_original_two_common_return, `Feit.E6TwistedTwoOriginalMatchedR45.original_two_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedTwoDegreeFixedR45
feit_assert_module_axioms Feit.E6TwistedTwoCommonReturnR45
feit_assert_module_axioms Feit.E6TwistedTwoOriginalMatchedR45

feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoDegreeFixedR45.left_eq_of_sum_and_degree
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoDegreeFixedR45.domain_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoDegreeFixedR45.coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoDegreeFixedR45.induced_two_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoDegreeFixedR45.induced_two_rational
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoCommonReturnR45.exists_original_two_common_return
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoOriginalMatchedR45.original_two_matched

feit_report_type Feit.E6TwistedTwoDegreeFixedR45.induced_two_rational
feit_report_type Feit.E6TwistedTwoCommonReturnR45.exists_original_two_common_return
feit_report_type Feit.E6TwistedTwoOriginalMatchedR45.original_two_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedTwoDegreeFixedR45, `Feit.E6TwistedTwoCommonReturnR45, `Feit.E6TwistedTwoOriginalMatchedR45] do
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
