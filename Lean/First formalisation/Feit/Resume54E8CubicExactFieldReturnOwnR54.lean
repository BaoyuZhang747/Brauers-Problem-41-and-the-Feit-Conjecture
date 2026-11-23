import Feit.AxiomGate
import Feit.E8CubicExactFieldReturnR54

/-! First new-only audit of six exact same-X field/return deductions.
The actual passed math parent is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8CubicExactFieldReturnR54.scalar_return_eq_one_iff_fixes_field,
      `Feit.E8CubicExactFieldReturnR54.field_le_of_phase,
      `Feit.E8CubicExactFieldReturnR54.field_le_cyclotomic_of_phase,
      `Feit.E8CubicExactFieldReturnR54.field_not_le_of_return,
      `Feit.E8CubicExactFieldReturnR54.field_not_le_of_phase_move,
      `Feit.E8CubicExactFieldReturnR54.field_not_le_of_residual_move] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicExactFieldReturnR54
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicExactFieldReturnR54.scalar_return_eq_one_iff_fixes_field
feit_report_type Feit.E8CubicExactFieldReturnR54.scalar_return_eq_one_iff_fixes_field
#print Feit.E8CubicExactFieldReturnR54.scalar_return_eq_one_iff_fixes_field
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicExactFieldReturnR54.field_le_of_phase
feit_report_type Feit.E8CubicExactFieldReturnR54.field_le_of_phase
#print Feit.E8CubicExactFieldReturnR54.field_le_of_phase
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicExactFieldReturnR54.field_le_cyclotomic_of_phase
feit_report_type Feit.E8CubicExactFieldReturnR54.field_le_cyclotomic_of_phase
#print Feit.E8CubicExactFieldReturnR54.field_le_cyclotomic_of_phase
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicExactFieldReturnR54.field_not_le_of_return
feit_report_type Feit.E8CubicExactFieldReturnR54.field_not_le_of_return
#print Feit.E8CubicExactFieldReturnR54.field_not_le_of_return
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicExactFieldReturnR54.field_not_le_of_phase_move
feit_report_type Feit.E8CubicExactFieldReturnR54.field_not_le_of_phase_move
#print Feit.E8CubicExactFieldReturnR54.field_not_le_of_phase_move
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicExactFieldReturnR54.field_not_le_of_residual_move
feit_report_type Feit.E8CubicExactFieldReturnR54.field_not_le_of_residual_move
#print Feit.E8CubicExactFieldReturnR54.field_not_le_of_residual_move

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicExactFieldReturnR54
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

