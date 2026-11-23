import Feit.AxiomGate
import Feit.B3OriginalPositiveFieldR44
import Feit.B3FaithfulOriginalFieldR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Only five declarations in the new ordinary-field source and faithful caller modules. Printed types may abbreviate deep terms; structural checks inspect serialized expressions. -/

run_cmd do
  for declaration in #[`Feit.B3OriginalPositiveFieldR44.field_label_fixed, `Feit.B3OriginalPositiveFieldR44.quotient_twist, `Feit.B3OriginalPositiveFieldR44.restricted_pair_field, `Feit.B3OriginalPositiveFieldR44.diagonal_square_from_quotient, `Feit.B3FaithfulOriginalFieldR44.original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3OriginalPositiveFieldR44
feit_assert_module_axioms Feit.B3FaithfulOriginalFieldR44

feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPositiveFieldR44.field_label_fixed
feit_report_type Feit.B3OriginalPositiveFieldR44.field_label_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPositiveFieldR44.quotient_twist
feit_report_type Feit.B3OriginalPositiveFieldR44.quotient_twist
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPositiveFieldR44.restricted_pair_field
feit_report_type Feit.B3OriginalPositiveFieldR44.restricted_pair_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPositiveFieldR44.diagonal_square_from_quotient
feit_report_type Feit.B3OriginalPositiveFieldR44.diagonal_square_from_quotient
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulOriginalFieldR44.original_realization
feit_report_type Feit.B3FaithfulOriginalFieldR44.original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3OriginalPositiveFieldR44, `Feit.B3FaithfulOriginalFieldR44] do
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
