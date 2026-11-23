import Feit.AxiomGate
import Feit.E7OrderSixRealMiddleR48
import Feit.E7OrderSixRealConductorR48
import Feit.E7OrderSixRationalJordanR48
import Feit.E7OrderSixAdjointParentR48

/-! Four new real-parent/rational-Jordan source modules only. Eight serialized
values and limited direct controls; four module gates/inventories and four
bounded qualified type reports. Original adjoint kernel/restriction source
binding and remaining final matched conclusions are separate. Printed
elisions remain qualified; no prior audit or proof replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7OrderSixRealMiddleR48.exists_extension_same_field_on_middle,
    `Feit.E7OrderSixRealConductorR48.exists_same_real_parent_extension,
    `Feit.E7OrderSixRationalJordanR48.original_parent_quotient_twist,
    `Feit.E7OrderSixRationalJordanR48.original_parent_fixed_of_residue,
    `Feit.E7OrderSixRationalJordanR48.original_normal_trace_rational,
    `Feit.E7OrderSixRationalJordanR48.original_parent_real,
    `Feit.E7OrderSixRationalJordanR48.original_parent_twelfth_bound,
    `Feit.E7OrderSixAdjointParentR48.original_descended_parent_data] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
feit_assert_module_axioms Feit.E7OrderSixRealMiddleR48
feit_assert_module_axioms Feit.E7OrderSixRealConductorR48
feit_assert_module_axioms Feit.E7OrderSixRationalJordanR48
feit_assert_module_axioms Feit.E7OrderSixAdjointParentR48
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRealMiddleR48.exists_extension_same_field_on_middle
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRealConductorR48.exists_same_real_parent_extension
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRationalJordanR48.original_parent_quotient_twist
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRationalJordanR48.original_parent_fixed_of_residue
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRationalJordanR48.original_normal_trace_rational
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRationalJordanR48.original_parent_real
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRationalJordanR48.original_parent_twelfth_bound
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixAdjointParentR48.original_descended_parent_data
feit_report_type Feit.E7OrderSixRealMiddleR48.exists_extension_same_field_on_middle
feit_report_type Feit.E7OrderSixRealConductorR48.exists_same_real_parent_extension
feit_report_type Feit.E7OrderSixRationalJordanR48.original_parent_twelfth_bound
feit_report_type Feit.E7OrderSixAdjointParentR48.original_descended_parent_data

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E7OrderSixRealMiddleR48,
    `Feit.E7OrderSixRealConductorR48,
    `Feit.E7OrderSixRationalJordanR48,
    `Feit.E7OrderSixAdjointParentR48] do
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
