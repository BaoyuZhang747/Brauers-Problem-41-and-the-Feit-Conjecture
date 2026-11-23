import Feit.AxiomGate
import Feit.ReeG4OriginalTorusOrderR57

/-! First stored check of the actual g4 torus order, its same rational
conjugated image, and insertion into the original raw data.
Every generated stored declaration is inventoried. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.ReeG4OriginalTorusOrderR57.two_part_lt,
      `Feit.ReeG4OriginalTorusOrderR57.conjugated_two_part_lt,
      `Feit.ReeG4OriginalTorusOrderR57.original_raw_data] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeG4OriginalTorusOrderR57
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalTorusOrderR57.two_part_lt
feit_report_type Feit.ReeG4OriginalTorusOrderR57.two_part_lt
#print Feit.ReeG4OriginalTorusOrderR57.two_part_lt
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalTorusOrderR57.conjugated_two_part_lt
feit_report_type Feit.ReeG4OriginalTorusOrderR57.conjugated_two_part_lt
#print Feit.ReeG4OriginalTorusOrderR57.conjugated_two_part_lt
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalTorusOrderR57.original_raw_data
feit_report_type Feit.ReeG4OriginalTorusOrderR57.original_raw_data
#print Feit.ReeG4OriginalTorusOrderR57.original_raw_data

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.ReeG4OriginalTorusOrderR57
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
