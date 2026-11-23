import Feit.AxiomGate
import Feit.OddDOriginalPacketIncidenceR54

/-! First new-only audit of the original enriched-pair incidence and same-character full actor composition.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalPacketIncidenceR54.assigned,
      `Feit.OddDOriginalPacketIncidenceR54.assigned_mem,
      `Feit.OddDOriginalPacketIncidenceR54.assigned_eq_iff,
      `Feit.OddDOriginalPacketIncidenceR54.assigned_equivariant,
      `Feit.OddDOriginalPacketIncidenceR54.assigned_bijective,
      `Feit.OddDOriginalPacketIncidenceR54.unique_contributing_orbit,
      `Feit.OddDOriginalPacketIncidenceR54.original_full_innerProduct] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalPacketIncidenceR54
feit_report_type Feit.OddDOriginalPacketIncidenceR54.assigned
#print Feit.OddDOriginalPacketIncidenceR54.assigned
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPacketIncidenceR54.assigned_mem
feit_report_type Feit.OddDOriginalPacketIncidenceR54.assigned_mem
#print Feit.OddDOriginalPacketIncidenceR54.assigned_mem
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPacketIncidenceR54.assigned_eq_iff
feit_report_type Feit.OddDOriginalPacketIncidenceR54.assigned_eq_iff
#print Feit.OddDOriginalPacketIncidenceR54.assigned_eq_iff
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPacketIncidenceR54.assigned_equivariant
feit_report_type Feit.OddDOriginalPacketIncidenceR54.assigned_equivariant
#print Feit.OddDOriginalPacketIncidenceR54.assigned_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPacketIncidenceR54.assigned_bijective
feit_report_type Feit.OddDOriginalPacketIncidenceR54.assigned_bijective
#print Feit.OddDOriginalPacketIncidenceR54.assigned_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPacketIncidenceR54.unique_contributing_orbit
feit_report_type Feit.OddDOriginalPacketIncidenceR54.unique_contributing_orbit
#print Feit.OddDOriginalPacketIncidenceR54.unique_contributing_orbit
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPacketIncidenceR54.original_full_innerProduct
feit_report_type Feit.OddDOriginalPacketIncidenceR54.original_full_innerProduct
#print Feit.OddDOriginalPacketIncidenceR54.original_full_innerProduct

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalPacketIncidenceR54] do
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

