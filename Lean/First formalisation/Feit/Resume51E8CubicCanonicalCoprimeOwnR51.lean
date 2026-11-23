import Feit.AxiomGate
import Feit.E8CubicOriginalCanonicalFieldsR51
import Feit.E8CubicOriginalCoprimeUpperR51

/-! First focused audit of the original canonical cusp field/fixity and
coprime-three upper construction. All nine new values and types are inspected;
no earlier native proof or audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8CubicOriginalCanonicalFieldsR51.original_order_three_power,
      `Feit.E8CubicOriginalCanonicalFieldsR51.original_inverse_parameter,
      `Feit.E8CubicOriginalCanonicalFieldsR51.original_coefficient_action,
      `Feit.E8CubicOriginalCanonicalFieldsR51.original_coefficient_fixed_iff,
      `Feit.E8CubicOriginalCanonicalFieldsR51.original_canonical_field,
      `Feit.E8CubicOriginalCanonicalFieldsR51.original_all_field_fixed,
      `Feit.E8CubicOriginalCanonicalFieldsR51.original_cusp_label,
      `Feit.E8CubicOriginalCoprimeUpperR51.original_prime_root_exclusion,
      `Feit.E8CubicOriginalCoprimeUpperR51.original_coprime_upper] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalCanonicalFieldsR51
feit_assert_module_axioms Feit.E8CubicOriginalCoprimeUpperR51

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8CubicOriginalCanonicalFieldsR51, `Feit.E8CubicOriginalCoprimeUpperR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName}: {declaration} kind={kind}"

feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCanonicalFieldsR51.original_order_three_power
feit_report_type Feit.E8CubicOriginalCanonicalFieldsR51.original_order_three_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCanonicalFieldsR51.original_inverse_parameter
feit_report_type Feit.E8CubicOriginalCanonicalFieldsR51.original_inverse_parameter
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCanonicalFieldsR51.original_coefficient_action
feit_report_type Feit.E8CubicOriginalCanonicalFieldsR51.original_coefficient_action
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCanonicalFieldsR51.original_coefficient_fixed_iff
feit_report_type Feit.E8CubicOriginalCanonicalFieldsR51.original_coefficient_fixed_iff
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCanonicalFieldsR51.original_canonical_field
feit_report_type Feit.E8CubicOriginalCanonicalFieldsR51.original_canonical_field
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCanonicalFieldsR51.original_all_field_fixed
feit_report_type Feit.E8CubicOriginalCanonicalFieldsR51.original_all_field_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCanonicalFieldsR51.original_cusp_label
feit_report_type Feit.E8CubicOriginalCanonicalFieldsR51.original_cusp_label
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCoprimeUpperR51.original_prime_root_exclusion
feit_report_type Feit.E8CubicOriginalCoprimeUpperR51.original_prime_root_exclusion
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCoprimeUpperR51.original_coprime_upper
feit_report_type Feit.E8CubicOriginalCoprimeUpperR51.original_coprime_upper
set_option pp.proofs true in
#print Feit.E8CubicOriginalCanonicalFieldsR51.original_canonical_field
set_option pp.proofs true in
#print Feit.E8CubicOriginalCoprimeUpperR51.original_coprime_upper

