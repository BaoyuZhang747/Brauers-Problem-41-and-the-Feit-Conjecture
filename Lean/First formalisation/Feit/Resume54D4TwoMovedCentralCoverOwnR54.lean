import Feit.AxiomGate
import Feit.D4TwoMovedCentralCoverR54

/-! First new-only raw-case application audit. Retained endpoints are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.D4TwoMovedCentralCoverR54.point_stabilizer_three,
      `Feit.D4TwoMovedCentralCoverR54.graph_fixed_point,
      `Feit.D4TwoMovedCentralCoverR54.stabilizer_eq_inner,
      `Feit.D4TwoMovedCentralCoverR54.original_moved_relation,
      `Feit.D4TwoMovedCentralCoverR54.prescribed_cover_clause] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.D4TwoMovedCentralCoverR54
feit_assert_no_direct_conclusion_hypothesis Feit.D4TwoMovedCentralCoverR54.point_stabilizer_three
feit_report_type Feit.D4TwoMovedCentralCoverR54.point_stabilizer_three
#print Feit.D4TwoMovedCentralCoverR54.point_stabilizer_three

feit_assert_no_direct_conclusion_hypothesis Feit.D4TwoMovedCentralCoverR54.graph_fixed_point
feit_report_type Feit.D4TwoMovedCentralCoverR54.graph_fixed_point
#print Feit.D4TwoMovedCentralCoverR54.graph_fixed_point

feit_assert_no_direct_conclusion_hypothesis Feit.D4TwoMovedCentralCoverR54.stabilizer_eq_inner
feit_report_type Feit.D4TwoMovedCentralCoverR54.stabilizer_eq_inner
#print Feit.D4TwoMovedCentralCoverR54.stabilizer_eq_inner

feit_assert_no_direct_conclusion_hypothesis Feit.D4TwoMovedCentralCoverR54.original_moved_relation
feit_report_type Feit.D4TwoMovedCentralCoverR54.original_moved_relation
#print Feit.D4TwoMovedCentralCoverR54.original_moved_relation

feit_assert_no_direct_conclusion_hypothesis Feit.D4TwoMovedCentralCoverR54.prescribed_cover_clause
feit_report_type Feit.D4TwoMovedCentralCoverR54.prescribed_cover_clause
#print Feit.D4TwoMovedCentralCoverR54.prescribed_cover_clause

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.D4TwoMovedCentralCoverR54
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
