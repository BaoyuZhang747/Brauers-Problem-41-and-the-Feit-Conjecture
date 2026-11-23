import Feit.AxiomGate
import Feit.E6ZeroOrientedJordanInputsR57

/-! First stored proof check of the original oriented Jordan field and positive-isogeny inputs on one canonical family. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroOrientedJordanInputsR57.coefficient_label_fixed,
      `Feit.E6ZeroOrientedJordanInputsR57.cubic_field_bound,
      `Feit.E6ZeroOrientedJordanInputsR57.inverse_parameter,
      `Feit.E6ZeroOrientedJordanInputsR57.conjugate_value,
      `Feit.E6ZeroOrientedJordanInputsR57.graph_value,
      `Feit.E6ZeroOrientedJordanInputsR57.field_value,
      `Feit.E6ZeroOrientedJordanInputsR57.original_rho_inputs] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroOrientedJordanInputsR57
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedJordanInputsR57.coefficient_label_fixed
feit_report_type Feit.E6ZeroOrientedJordanInputsR57.coefficient_label_fixed
#print Feit.E6ZeroOrientedJordanInputsR57.coefficient_label_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedJordanInputsR57.cubic_field_bound
feit_report_type Feit.E6ZeroOrientedJordanInputsR57.cubic_field_bound
#print Feit.E6ZeroOrientedJordanInputsR57.cubic_field_bound
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedJordanInputsR57.inverse_parameter
feit_report_type Feit.E6ZeroOrientedJordanInputsR57.inverse_parameter
#print Feit.E6ZeroOrientedJordanInputsR57.inverse_parameter
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedJordanInputsR57.conjugate_value
feit_report_type Feit.E6ZeroOrientedJordanInputsR57.conjugate_value
#print Feit.E6ZeroOrientedJordanInputsR57.conjugate_value
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedJordanInputsR57.graph_value
feit_report_type Feit.E6ZeroOrientedJordanInputsR57.graph_value
#print Feit.E6ZeroOrientedJordanInputsR57.graph_value
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedJordanInputsR57.field_value
feit_report_type Feit.E6ZeroOrientedJordanInputsR57.field_value
#print Feit.E6ZeroOrientedJordanInputsR57.field_value
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedJordanInputsR57.original_rho_inputs
feit_report_type Feit.E6ZeroOrientedJordanInputsR57.original_rho_inputs
#print Feit.E6ZeroOrientedJordanInputsR57.original_rho_inputs


run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroOrientedJordanInputsR57] do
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

