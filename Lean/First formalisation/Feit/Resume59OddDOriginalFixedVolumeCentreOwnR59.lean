import Feit.AxiomGate
import Feit.OddDOriginalFixedVolumeCentreR59

/-! Focused first-own of the original fixed-volume centre application. Twelve stored
exports, five theorem controls, twelve individual telescopes, the precise Prop
source structure/mk diagnostics, and full optional-value inventory. No inhabitant. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedSupports,
      `Feit.OddDOriginalFixedVolumeCentreR59.originalFixed,
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateMap,
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateMap_bijective,
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateEquiv,
      `Feit.OddDOriginalFixedVolumeCentreR59.originalFixed_finite,
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinate_central_iff,
      `Feit.OddDOriginalFixedVolumeCentreR59.radicalSupports,
      `Feit.OddDOriginalFixedVolumeCentreR59.centreCoordinateMap,
      `Feit.OddDOriginalFixedVolumeCentreR59.centreCoordinateEquiv,
      `Feit.OddDOriginalFixedVolumeCentreR59.case_A_centre_index,
      `Feit.OddDOriginalFixedVolumeCentreR59.case_C_centre_index] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalFixedVolumeCentreR59
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateMap_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeCentreR59.originalFixed_finite
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinate_central_iff
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeCentreR59.case_A_centre_index
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeCentreR59.case_C_centre_index
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.fixedSupports
#print Feit.OddDOriginalFixedVolumeCentreR59.fixedSupports
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.originalFixed
#print Feit.OddDOriginalFixedVolumeCentreR59.originalFixed
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateMap
#print Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateMap
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateMap_bijective
#print Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateMap_bijective
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateEquiv
#print Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateEquiv
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.originalFixed_finite
#print Feit.OddDOriginalFixedVolumeCentreR59.originalFixed_finite
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinate_central_iff
#print Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinate_central_iff
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.radicalSupports
#print Feit.OddDOriginalFixedVolumeCentreR59.radicalSupports
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.centreCoordinateMap
#print Feit.OddDOriginalFixedVolumeCentreR59.centreCoordinateMap
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.centreCoordinateEquiv
#print Feit.OddDOriginalFixedVolumeCentreR59.centreCoordinateEquiv
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.case_A_centre_index
#print Feit.OddDOriginalFixedVolumeCentreR59.case_A_centre_index
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.case_C_centre_index
#print Feit.OddDOriginalFixedVolumeCentreR59.case_C_centre_index

feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.OriginalSignedInput
feit_report_type Feit.OddDOriginalFixedVolumeCentreR59.OriginalSignedInput.mk
#print Feit.OddDOriginalFixedVolumeCentreR59.OriginalSignedInput

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedSupports,
      `Feit.OddDOriginalFixedVolumeCentreR59.originalFixed,
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateMap,
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateMap_bijective,
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinateEquiv,
      `Feit.OddDOriginalFixedVolumeCentreR59.originalFixed_finite,
      `Feit.OddDOriginalFixedVolumeCentreR59.fixedCoordinate_central_iff,
      `Feit.OddDOriginalFixedVolumeCentreR59.radicalSupports,
      `Feit.OddDOriginalFixedVolumeCentreR59.centreCoordinateMap,
      `Feit.OddDOriginalFixedVolumeCentreR59.centreCoordinateEquiv,
      `Feit.OddDOriginalFixedVolumeCentreR59.case_A_centre_index,
      `Feit.OddDOriginalFixedVolumeCentreR59.case_C_centre_index] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalFixedVolumeCentreR59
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
