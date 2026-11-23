import Feit.AxiomGate
import Feit.OddDOriginalEnrichedActionR55

/-! First new-only audit of the literal SAME-projector enriched group action from actual subgroup conjugation.
Exact passed mathematical parent is mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalEnrichedActionR55.move_one,
      `Feit.OddDOriginalEnrichedActionR55.move_mul,
      `Feit.OddDOriginalEnrichedActionR55.action,
      `Feit.OddDOriginalEnrichedActionR55.action_base,
      `Feit.OddDOriginalEnrichedActionR55.action_character] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalEnrichedActionR55
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEnrichedActionR55.move_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEnrichedActionR55.move_mul
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEnrichedActionR55.action_base
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEnrichedActionR55.action_character
feit_report_type Feit.OddDOriginalEnrichedActionR55.move_one
#print Feit.OddDOriginalEnrichedActionR55.move_one
feit_report_type Feit.OddDOriginalEnrichedActionR55.move_mul
#print Feit.OddDOriginalEnrichedActionR55.move_mul
feit_report_type Feit.OddDOriginalEnrichedActionR55.action
#print Feit.OddDOriginalEnrichedActionR55.action
feit_report_type Feit.OddDOriginalEnrichedActionR55.action_base
#print Feit.OddDOriginalEnrichedActionR55.action_base
feit_report_type Feit.OddDOriginalEnrichedActionR55.action_character
#print Feit.OddDOriginalEnrichedActionR55.action_character

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalEnrichedActionR55] do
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

