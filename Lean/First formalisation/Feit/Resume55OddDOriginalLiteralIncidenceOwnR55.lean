import Feit.AxiomGate
import Feit.OddDOriginalLiteralIncidenceR55

/-! First new-only audit of the same original projected incidence transport.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalLiteralIncidenceR55.Packet,
      `Feit.OddDOriginalLiteralIncidenceR55.incidence,
      `Feit.OddDOriginalLiteralIncidenceR55.unique_packet,
      `Feit.OddDOriginalLiteralIncidenceR55.incidence_equivariant,
      `Feit.OddDOriginalLiteralIncidenceR55.original_incidence_bijection] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalLiteralIncidenceR55
feit_report_type Feit.OddDOriginalLiteralIncidenceR55.Packet
#print Feit.OddDOriginalLiteralIncidenceR55.Packet
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralIncidenceR55.incidence
feit_report_type Feit.OddDOriginalLiteralIncidenceR55.incidence
#print Feit.OddDOriginalLiteralIncidenceR55.incidence
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralIncidenceR55.unique_packet
feit_report_type Feit.OddDOriginalLiteralIncidenceR55.unique_packet
#print Feit.OddDOriginalLiteralIncidenceR55.unique_packet
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralIncidenceR55.incidence_equivariant
feit_report_type Feit.OddDOriginalLiteralIncidenceR55.incidence_equivariant
#print Feit.OddDOriginalLiteralIncidenceR55.incidence_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralIncidenceR55.original_incidence_bijection
feit_report_type Feit.OddDOriginalLiteralIncidenceR55.original_incidence_bijection
#print Feit.OddDOriginalLiteralIncidenceR55.original_incidence_bijection

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalLiteralIncidenceR55] do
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

