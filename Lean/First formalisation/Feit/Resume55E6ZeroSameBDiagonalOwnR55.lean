import Feit.AxiomGate
import Feit.E6ZeroSameBDiagonalR55

/-! First new-only audit of SAME B/Delta original attachment. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroSameBDiagonalR55.same_B_memberships,
      `Feit.E6ZeroSameBDiagonalR55.cyclic_commutes_diagonal,
      `Feit.E6ZeroSameBDiagonalR55.cyclic_disjoint_diagonal,
      `Feit.E6ZeroSameBDiagonalR55.same_lift_diagonal_conjugation,
      `Feit.E6ZeroSameBDiagonalR55.same_lift_normalizes_diagonal,
      `Feit.E6ZeroSameBDiagonalR55.graph_normalizes_diagonal,
      `Feit.E6ZeroSameBDiagonalR55.same_B_ambient_diagonal_data] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroSameBDiagonalR55
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroSameBDiagonalR55.same_B_memberships
feit_report_type Feit.E6ZeroSameBDiagonalR55.same_B_memberships
#print Feit.E6ZeroSameBDiagonalR55.same_B_memberships
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroSameBDiagonalR55.cyclic_commutes_diagonal
feit_report_type Feit.E6ZeroSameBDiagonalR55.cyclic_commutes_diagonal
#print Feit.E6ZeroSameBDiagonalR55.cyclic_commutes_diagonal
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroSameBDiagonalR55.cyclic_disjoint_diagonal
feit_report_type Feit.E6ZeroSameBDiagonalR55.cyclic_disjoint_diagonal
#print Feit.E6ZeroSameBDiagonalR55.cyclic_disjoint_diagonal
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroSameBDiagonalR55.same_lift_diagonal_conjugation
feit_report_type Feit.E6ZeroSameBDiagonalR55.same_lift_diagonal_conjugation
#print Feit.E6ZeroSameBDiagonalR55.same_lift_diagonal_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroSameBDiagonalR55.same_lift_normalizes_diagonal
feit_report_type Feit.E6ZeroSameBDiagonalR55.same_lift_normalizes_diagonal
#print Feit.E6ZeroSameBDiagonalR55.same_lift_normalizes_diagonal
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroSameBDiagonalR55.graph_normalizes_diagonal
feit_report_type Feit.E6ZeroSameBDiagonalR55.graph_normalizes_diagonal
#print Feit.E6ZeroSameBDiagonalR55.graph_normalizes_diagonal
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroSameBDiagonalR55.same_B_ambient_diagonal_data
feit_report_type Feit.E6ZeroSameBDiagonalR55.same_B_ambient_diagonal_data
#print Feit.E6ZeroSameBDiagonalR55.same_B_ambient_diagonal_data


run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroSameBDiagonalR55] do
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

