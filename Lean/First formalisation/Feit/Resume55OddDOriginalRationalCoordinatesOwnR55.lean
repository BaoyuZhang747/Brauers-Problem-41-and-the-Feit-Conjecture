import Feit.AxiomGate
import Feit.OddDOriginalRationalCoordinatesR55

/-! First new-only audit of the actual rational-centralizer subgroup/projector coordinates and inverse-left transport.
Exact passed mathematical parent is mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalRationalCoordinatesR55.subgroupEquiv,
      `Feit.OddDOriginalRationalCoordinatesR55.subgroupEquiv_val,
      `Feit.OddDOriginalRationalCoordinatesR55.original_restrict,
      `Feit.OddDOriginalRationalCoordinatesR55.occurrence_pairing,
      `Feit.OddDOriginalRationalCoordinatesR55.occurringEquiv,
      `Feit.OddDOriginalRationalCoordinatesR55.coordinates,
      `Feit.OddDOriginalRationalCoordinatesR55.coordinates_apply,
      `Feit.OddDOriginalRationalCoordinatesR55.coordinates_transport] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRationalCoordinatesR55
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRationalCoordinatesR55.subgroupEquiv_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRationalCoordinatesR55.original_restrict
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRationalCoordinatesR55.occurrence_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRationalCoordinatesR55.coordinates_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRationalCoordinatesR55.coordinates_transport
feit_report_type Feit.OddDOriginalRationalCoordinatesR55.subgroupEquiv
#print Feit.OddDOriginalRationalCoordinatesR55.subgroupEquiv
feit_report_type Feit.OddDOriginalRationalCoordinatesR55.subgroupEquiv_val
#print Feit.OddDOriginalRationalCoordinatesR55.subgroupEquiv_val
feit_report_type Feit.OddDOriginalRationalCoordinatesR55.original_restrict
#print Feit.OddDOriginalRationalCoordinatesR55.original_restrict
feit_report_type Feit.OddDOriginalRationalCoordinatesR55.occurrence_pairing
#print Feit.OddDOriginalRationalCoordinatesR55.occurrence_pairing
feit_report_type Feit.OddDOriginalRationalCoordinatesR55.occurringEquiv
#print Feit.OddDOriginalRationalCoordinatesR55.occurringEquiv
feit_report_type Feit.OddDOriginalRationalCoordinatesR55.coordinates
#print Feit.OddDOriginalRationalCoordinatesR55.coordinates
feit_report_type Feit.OddDOriginalRationalCoordinatesR55.coordinates_apply
#print Feit.OddDOriginalRationalCoordinatesR55.coordinates_apply
feit_report_type Feit.OddDOriginalRationalCoordinatesR55.coordinates_transport
#print Feit.OddDOriginalRationalCoordinatesR55.coordinates_transport

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalRationalCoordinatesR55] do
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

