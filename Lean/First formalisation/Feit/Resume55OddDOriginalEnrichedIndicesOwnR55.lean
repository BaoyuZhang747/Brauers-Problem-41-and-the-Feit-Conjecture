import Feit.AxiomGate
import Feit.OddDOriginalEnrichedIndicesR55

/-! First new-only audit of the literal SAME-projector enriched indices, fibre coordinates and forward transport.
Exact passed mathematical parent is mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalEnrichedIndicesR55.Occurring,
      `Feit.OddDOriginalEnrichedIndicesR55.Index,
      `Feit.OddDOriginalEnrichedIndicesR55.fiberCoordinates,
      `Feit.OddDOriginalEnrichedIndicesR55.forward,
      `Feit.OddDOriginalEnrichedIndicesR55.forward_apply,
      `Feit.OddDOriginalEnrichedIndicesR55.move,
      `Feit.OddDOriginalEnrichedIndicesR55.move_base,
      `Feit.OddDOriginalEnrichedIndicesR55.move_character,
      `Feit.OddDOriginalEnrichedIndicesR55.coordinates_move] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalEnrichedIndicesR55
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEnrichedIndicesR55.forward_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEnrichedIndicesR55.move_base
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEnrichedIndicesR55.move_character
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEnrichedIndicesR55.coordinates_move
feit_report_type Feit.OddDOriginalEnrichedIndicesR55.Occurring
#print Feit.OddDOriginalEnrichedIndicesR55.Occurring
feit_report_type Feit.OddDOriginalEnrichedIndicesR55.Index
#print Feit.OddDOriginalEnrichedIndicesR55.Index
feit_report_type Feit.OddDOriginalEnrichedIndicesR55.fiberCoordinates
#print Feit.OddDOriginalEnrichedIndicesR55.fiberCoordinates
feit_report_type Feit.OddDOriginalEnrichedIndicesR55.forward
#print Feit.OddDOriginalEnrichedIndicesR55.forward
feit_report_type Feit.OddDOriginalEnrichedIndicesR55.forward_apply
#print Feit.OddDOriginalEnrichedIndicesR55.forward_apply
feit_report_type Feit.OddDOriginalEnrichedIndicesR55.move
#print Feit.OddDOriginalEnrichedIndicesR55.move
feit_report_type Feit.OddDOriginalEnrichedIndicesR55.move_base
#print Feit.OddDOriginalEnrichedIndicesR55.move_base
feit_report_type Feit.OddDOriginalEnrichedIndicesR55.move_character
#print Feit.OddDOriginalEnrichedIndicesR55.move_character
feit_report_type Feit.OddDOriginalEnrichedIndicesR55.coordinates_move
#print Feit.OddDOriginalEnrichedIndicesR55.coordinates_move

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalEnrichedIndicesR55] do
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

