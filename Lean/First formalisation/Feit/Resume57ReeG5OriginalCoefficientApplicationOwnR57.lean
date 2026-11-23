import Feit.AxiomGate
import Feit.ReeG5OriginalCoefficientApplicationR57

/-! First stored check of the exact signed coefficient transport, actual
toral virtual character, coefficient-series deduction and original g5 caller.
All stored private and generated declarations are inventoried; the fixed
ToralData header is printed without an arbitrary inhabitant claim. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.ReeG5OriginalCoefficientApplicationR57.integer_constituent_coefficient,
      `Feit.ReeG5OriginalCoefficientApplicationR57.toralVirtual,
      `Feit.ReeG5OriginalCoefficientApplicationR57.coefficient_series,
      `Feit.ReeG5OriginalCoefficientApplicationR57.original_g5] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeG5OriginalCoefficientApplicationR57
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG5OriginalCoefficientApplicationR57.integer_constituent_coefficient
feit_report_type Feit.ReeG5OriginalCoefficientApplicationR57.integer_constituent_coefficient
#print Feit.ReeG5OriginalCoefficientApplicationR57.integer_constituent_coefficient
feit_report_type Feit.ReeG5OriginalCoefficientApplicationR57.toralVirtual
#print Feit.ReeG5OriginalCoefficientApplicationR57.toralVirtual
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG5OriginalCoefficientApplicationR57.coefficient_series
feit_report_type Feit.ReeG5OriginalCoefficientApplicationR57.coefficient_series
#print Feit.ReeG5OriginalCoefficientApplicationR57.coefficient_series
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG5OriginalCoefficientApplicationR57.original_g5
feit_report_type Feit.ReeG5OriginalCoefficientApplicationR57.original_g5
#print Feit.ReeG5OriginalCoefficientApplicationR57.original_g5
feit_report_type Feit.ReeG5OriginalCoefficientApplicationR57.ToralData

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.ReeG5OriginalCoefficientApplicationR57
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
