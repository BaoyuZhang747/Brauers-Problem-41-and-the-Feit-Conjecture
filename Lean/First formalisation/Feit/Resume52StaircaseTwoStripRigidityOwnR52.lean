import Feit.AxiomGate
import Feit.StaircaseTwoStripRigidityR52

/-! First new-only audit of the original staircase two-strip row calculation.
No cached Mathlib or inherited Feit declaration is re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.StaircaseTwoStripRigidityR52.row_removal_rigidity,
      `Feit.StaircaseTwoStripRigidityR52.two_strip_residual_rows] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.StaircaseTwoStripRigidityR52
feit_assert_no_direct_conclusion_hypothesis Feit.StaircaseTwoStripRigidityR52.row_removal_rigidity
feit_report_type Feit.StaircaseTwoStripRigidityR52.row_removal_rigidity
feit_assert_no_direct_conclusion_hypothesis Feit.StaircaseTwoStripRigidityR52.two_strip_residual_rows
feit_report_type Feit.StaircaseTwoStripRigidityR52.two_strip_residual_rows

#print Feit.StaircaseTwoStripRigidityR52.row_removal_rigidity
#print Feit.StaircaseTwoStripRigidityR52.two_strip_residual_rows

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.StaircaseTwoStripRigidityR52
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
