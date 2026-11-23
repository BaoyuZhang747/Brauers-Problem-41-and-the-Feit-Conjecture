import Feit.AxiomGate
import Feit.EvenDOriginalDLOrdinaryR57

/-! First audit of the SAME initial action and ordinary comparison. Complete stored inventory includes the private cover cancellation, mono and conjugation proofs. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDOriginalDLOrdinaryR57.lowerPoint,
      `Feit.EvenDOriginalDLOrdinaryR57.lowerPoint_fixed,
      `Feit.EvenDOriginalDLOrdinaryR57.initialAction,
      `Feit.EvenDOriginalDLOrdinaryR57.initial_action_iso,
      `Feit.EvenDOriginalDLOrdinaryR57.initialGeometry,
      `Feit.EvenDOriginalDLOrdinaryR57.initial_ordinary] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalDLOrdinaryR57
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOrdinaryR57.lowerPoint
feit_report_type Feit.EvenDOriginalDLOrdinaryR57.lowerPoint
#print Feit.EvenDOriginalDLOrdinaryR57.lowerPoint
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOrdinaryR57.lowerPoint_fixed
feit_report_type Feit.EvenDOriginalDLOrdinaryR57.lowerPoint_fixed
#print Feit.EvenDOriginalDLOrdinaryR57.lowerPoint_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOrdinaryR57.initialAction
feit_report_type Feit.EvenDOriginalDLOrdinaryR57.initialAction
#print Feit.EvenDOriginalDLOrdinaryR57.initialAction
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOrdinaryR57.initial_action_iso
feit_report_type Feit.EvenDOriginalDLOrdinaryR57.initial_action_iso
#print Feit.EvenDOriginalDLOrdinaryR57.initial_action_iso
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOrdinaryR57.initialGeometry
feit_report_type Feit.EvenDOriginalDLOrdinaryR57.initialGeometry
#print Feit.EvenDOriginalDLOrdinaryR57.initialGeometry
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOrdinaryR57.initial_ordinary
feit_report_type Feit.EvenDOriginalDLOrdinaryR57.initial_ordinary
#print Feit.EvenDOriginalDLOrdinaryR57.initial_ordinary

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDOriginalDLOrdinaryR57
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
