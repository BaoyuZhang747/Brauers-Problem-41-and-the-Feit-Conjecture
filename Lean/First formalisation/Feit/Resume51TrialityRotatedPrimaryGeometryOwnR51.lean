import Feit.AxiomGate
import Feit.TrialityOriginalRotatedPrimaryGeometryR51

/-! First focused audit of the original rotated primary geometry application.
All earlier geometry/action/count audits are retained without replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalRotatedPrimaryGeometryR51.originalLowerPoints,
      `Feit.TrialityOriginalRotatedPrimaryGeometryR51.original_rotated_primary_geometry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalRotatedPrimaryGeometryR51
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRotatedPrimaryGeometryR51.original_rotated_primary_geometry
feit_report_type Feit.TrialityOriginalRotatedPrimaryGeometryR51.originalLowerPoints
feit_report_type Feit.TrialityOriginalRotatedPrimaryGeometryR51.original_rotated_primary_geometry
#print Feit.TrialityOriginalRotatedPrimaryGeometryR51.original_rotated_primary_geometry

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalRotatedPrimaryGeometryR51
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
