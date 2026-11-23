import Feit.AxiomGate
import Feit.F42OriginalCoverPopulationR55

/-! First new-only audit of the exact F42 actual-cover attachment.
The retained original branch proofs are not re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.F42OriginalCoverPopulationR55.descendedCharacter,
      `Feit.F42OriginalCoverPopulationR55.nonfaithful_relation,
      `Feit.F42OriginalCoverPopulationR55.full_stabilizer,
      `Feit.F42OriginalCoverPopulationR55.source_condition,
      `Feit.F42OriginalCoverPopulationR55.has_source] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.F42OriginalCoverPopulationR55
feit_assert_no_direct_conclusion_hypothesis Feit.F42OriginalCoverPopulationR55.nonfaithful_relation
feit_assert_no_direct_conclusion_hypothesis Feit.F42OriginalCoverPopulationR55.full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.F42OriginalCoverPopulationR55.source_condition
feit_assert_no_direct_conclusion_hypothesis Feit.F42OriginalCoverPopulationR55.has_source
feit_report_type Feit.F42OriginalCoverPopulationR55.descendedCharacter
#print Feit.F42OriginalCoverPopulationR55.descendedCharacter
feit_report_type Feit.F42OriginalCoverPopulationR55.nonfaithful_relation
#print Feit.F42OriginalCoverPopulationR55.nonfaithful_relation
feit_report_type Feit.F42OriginalCoverPopulationR55.full_stabilizer
#print Feit.F42OriginalCoverPopulationR55.full_stabilizer
feit_report_type Feit.F42OriginalCoverPopulationR55.source_condition
#print Feit.F42OriginalCoverPopulationR55.source_condition
feit_report_type Feit.F42OriginalCoverPopulationR55.has_source
#print Feit.F42OriginalCoverPopulationR55.has_source

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.F42OriginalCoverPopulationR55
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
