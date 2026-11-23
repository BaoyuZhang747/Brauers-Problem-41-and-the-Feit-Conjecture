import Feit.AxiomGate
import Feit.F42FaithfulTableFieldsR55

/-! First new-only audit of the exact faithful F42 table field application.
The retained original branch proofs are not re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.F42FaithfulTableFieldsR55.rowKind,
      `Feit.F42FaithfulTableFieldsR55.Kind.moved,
      `Feit.F42FaithfulTableFieldsR55.Kind.outer,
      `Feit.F42FaithfulTableFieldsR55.Kind.fixedCarrier,
      `Feit.F42FaithfulTableFieldsR55.Kind.order,
      `Feit.F42FaithfulTableFieldsR55.zeta,
      `Feit.F42FaithfulTableFieldsR55.originalField,
      `Feit.F42FaithfulTableFieldsR55.extensionField,
      `Feit.F42FaithfulTableFieldsR55.order_pos,
      `Feit.F42FaithfulTableFieldsR55.moved_odd,
      `Feit.F42FaithfulTableFieldsR55.moved_field_le,
      `Feit.F42FaithfulTableFieldsR55.fixed_field_le,
      `Feit.F42FaithfulTableFieldsR55.outer_field_join] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.F42FaithfulTableFieldsR55
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulTableFieldsR55.order_pos
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulTableFieldsR55.moved_odd
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulTableFieldsR55.moved_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulTableFieldsR55.fixed_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.F42FaithfulTableFieldsR55.outer_field_join
feit_report_type Feit.F42FaithfulTableFieldsR55.rowKind
#print Feit.F42FaithfulTableFieldsR55.rowKind
feit_report_type Feit.F42FaithfulTableFieldsR55.Kind.moved
#print Feit.F42FaithfulTableFieldsR55.Kind.moved
feit_report_type Feit.F42FaithfulTableFieldsR55.Kind.outer
#print Feit.F42FaithfulTableFieldsR55.Kind.outer
feit_report_type Feit.F42FaithfulTableFieldsR55.Kind.fixedCarrier
#print Feit.F42FaithfulTableFieldsR55.Kind.fixedCarrier
feit_report_type Feit.F42FaithfulTableFieldsR55.Kind.order
#print Feit.F42FaithfulTableFieldsR55.Kind.order
feit_report_type Feit.F42FaithfulTableFieldsR55.zeta
#print Feit.F42FaithfulTableFieldsR55.zeta
feit_report_type Feit.F42FaithfulTableFieldsR55.originalField
#print Feit.F42FaithfulTableFieldsR55.originalField
feit_report_type Feit.F42FaithfulTableFieldsR55.extensionField
#print Feit.F42FaithfulTableFieldsR55.extensionField
feit_report_type Feit.F42FaithfulTableFieldsR55.order_pos
#print Feit.F42FaithfulTableFieldsR55.order_pos
feit_report_type Feit.F42FaithfulTableFieldsR55.moved_odd
#print Feit.F42FaithfulTableFieldsR55.moved_odd
feit_report_type Feit.F42FaithfulTableFieldsR55.moved_field_le
#print Feit.F42FaithfulTableFieldsR55.moved_field_le
feit_report_type Feit.F42FaithfulTableFieldsR55.fixed_field_le
#print Feit.F42FaithfulTableFieldsR55.fixed_field_le
feit_report_type Feit.F42FaithfulTableFieldsR55.outer_field_join
#print Feit.F42FaithfulTableFieldsR55.outer_field_join
feit_report_type Feit.F42FaithfulTableFieldsR55.Kind
feit_report_type Feit.F42FaithfulTableFieldsR55.PeriodInputs

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.F42FaithfulTableFieldsR55
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
