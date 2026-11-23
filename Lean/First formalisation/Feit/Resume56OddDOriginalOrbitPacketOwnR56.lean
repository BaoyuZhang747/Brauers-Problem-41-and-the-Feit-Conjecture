import Feit.AxiomGate
import Feit.OddDOriginalOrbitPacketR56

/-! First new-only audit of the literal SAME-projector N-orbit-to-packet descent and surjectivity.
Exact passed mathematical parent is mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalOrbitPacketR56.indexIncidence,
      `Feit.OddDOriginalOrbitPacketR56.assignedIndex,
      `Feit.OddDOriginalOrbitPacketR56.assignedIndex_mem,
      `Feit.OddDOriginalOrbitPacketR56.incidence_transport,
      `Feit.OddDOriginalOrbitPacketR56.assignedIndex_inner,
      `Feit.OddDOriginalOrbitPacketR56.quotientPacket,
      `Feit.OddDOriginalOrbitPacketR56.quotientPacket_mk,
      `Feit.OddDOriginalOrbitPacketR56.quotientPacket_incidence,
      `Feit.OddDOriginalOrbitPacketR56.quotientPacket_surjective] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalOrbitPacketR56
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrbitPacketR56.assignedIndex_mem
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrbitPacketR56.incidence_transport
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrbitPacketR56.assignedIndex_inner
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrbitPacketR56.quotientPacket_mk
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrbitPacketR56.quotientPacket_incidence
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrbitPacketR56.quotientPacket_surjective
feit_report_type Feit.OddDOriginalOrbitPacketR56.indexIncidence
#print Feit.OddDOriginalOrbitPacketR56.indexIncidence
feit_report_type Feit.OddDOriginalOrbitPacketR56.assignedIndex
#print Feit.OddDOriginalOrbitPacketR56.assignedIndex
feit_report_type Feit.OddDOriginalOrbitPacketR56.assignedIndex_mem
#print Feit.OddDOriginalOrbitPacketR56.assignedIndex_mem
feit_report_type Feit.OddDOriginalOrbitPacketR56.incidence_transport
#print Feit.OddDOriginalOrbitPacketR56.incidence_transport
feit_report_type Feit.OddDOriginalOrbitPacketR56.assignedIndex_inner
#print Feit.OddDOriginalOrbitPacketR56.assignedIndex_inner
feit_report_type Feit.OddDOriginalOrbitPacketR56.quotientPacket
#print Feit.OddDOriginalOrbitPacketR56.quotientPacket
feit_report_type Feit.OddDOriginalOrbitPacketR56.quotientPacket_mk
#print Feit.OddDOriginalOrbitPacketR56.quotientPacket_mk
feit_report_type Feit.OddDOriginalOrbitPacketR56.quotientPacket_incidence
#print Feit.OddDOriginalOrbitPacketR56.quotientPacket_incidence
feit_report_type Feit.OddDOriginalOrbitPacketR56.quotientPacket_surjective
#print Feit.OddDOriginalOrbitPacketR56.quotientPacket_surjective

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalOrbitPacketR56] do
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

