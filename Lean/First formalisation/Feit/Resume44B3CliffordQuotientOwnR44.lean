import Feit.AxiomGate
import Feit.B3CliffordFactorCommutationR44
import Feit.B3PerfectQuotientActionsR44
import Feit.B3FaithfulCliffordQuotientR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Only eleven declarations in the three next original R44 modules. -/

run_cmd do
  for declaration in #[`Feit.B3CliffordFactorCommutationR44.even_supported_commute, `Feit.B3CliffordFactorCommutationR44.factor_commute, `Feit.B3CliffordFactorCommutationR44.productMap, `Feit.B3CliffordFactorCommutationR44.productMap_left, `Feit.B3CliffordFactorCommutationR44.productMap_right, `Feit.B3PerfectQuotientActionsR44.descent_conjugation, `Feit.B3PerfectQuotientActionsR44.descent_from_square, `Feit.B3PerfectQuotientActionsR44.field_order, `Feit.B3PerfectQuotientActionsR44.field_outer, `Feit.B3PerfectQuotientActionsR44.normal_form, `Feit.B3FaithfulCliffordQuotientR44.original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3CliffordFactorCommutationR44
feit_assert_module_axioms Feit.B3PerfectQuotientActionsR44
feit_assert_module_axioms Feit.B3FaithfulCliffordQuotientR44

feit_assert_no_direct_conclusion_hypothesis Feit.B3CliffordFactorCommutationR44.even_supported_commute
feit_report_type Feit.B3CliffordFactorCommutationR44.even_supported_commute
feit_assert_no_direct_conclusion_hypothesis Feit.B3CliffordFactorCommutationR44.factor_commute
feit_report_type Feit.B3CliffordFactorCommutationR44.factor_commute
feit_assert_no_direct_conclusion_hypothesis Feit.B3CliffordFactorCommutationR44.productMap
feit_report_type Feit.B3CliffordFactorCommutationR44.productMap
feit_assert_no_direct_conclusion_hypothesis Feit.B3CliffordFactorCommutationR44.productMap_left
feit_report_type Feit.B3CliffordFactorCommutationR44.productMap_left
feit_assert_no_direct_conclusion_hypothesis Feit.B3CliffordFactorCommutationR44.productMap_right
feit_report_type Feit.B3CliffordFactorCommutationR44.productMap_right
feit_assert_no_direct_conclusion_hypothesis Feit.B3PerfectQuotientActionsR44.descent_conjugation
feit_report_type Feit.B3PerfectQuotientActionsR44.descent_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.B3PerfectQuotientActionsR44.descent_from_square
feit_report_type Feit.B3PerfectQuotientActionsR44.descent_from_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3PerfectQuotientActionsR44.field_order
feit_report_type Feit.B3PerfectQuotientActionsR44.field_order
feit_assert_no_direct_conclusion_hypothesis Feit.B3PerfectQuotientActionsR44.field_outer
feit_report_type Feit.B3PerfectQuotientActionsR44.field_outer
feit_assert_no_direct_conclusion_hypothesis Feit.B3PerfectQuotientActionsR44.normal_form
feit_report_type Feit.B3PerfectQuotientActionsR44.normal_form
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulCliffordQuotientR44.original_realization
feit_report_type Feit.B3FaithfulCliffordQuotientR44.original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3CliffordFactorCommutationR44, `Feit.B3PerfectQuotientActionsR44, `Feit.B3FaithfulCliffordQuotientR44] do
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
