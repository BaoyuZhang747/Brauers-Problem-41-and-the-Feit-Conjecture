import Feit.AxiomGate
import Feit.OddDOriginalFixedVolumeProjectorR59

/-! Focused first-own of the original fixed-volume projector application. Eleven
stored exports, five theorem controls, eleven individual telescopes and full
optional-value inventory. SAME original data and all private/generated values. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarElement,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarSubgroup,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarCentreInclusion,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarGenerator,
      `Feit.OddDOriginalFixedVolumeProjectorR59.commutator_is_scalar,
      `Feit.OddDOriginalFixedVolumeProjectorR59.commutator_central,
      `Feit.OddDOriginalFixedVolumeProjectorR59.noncentral_pairing,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarImage,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarCharacter,
      `Feit.OddDOriginalFixedVolumeProjectorR59.case_A_projector_dimension,
      `Feit.OddDOriginalFixedVolumeProjectorR59.case_C_projector_dimension] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalFixedVolumeProjectorR59
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeProjectorR59.commutator_is_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeProjectorR59.commutator_central
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeProjectorR59.noncentral_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeProjectorR59.case_A_projector_dimension
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeProjectorR59.case_C_projector_dimension
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.scalarElement
#print Feit.OddDOriginalFixedVolumeProjectorR59.scalarElement
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.scalarSubgroup
#print Feit.OddDOriginalFixedVolumeProjectorR59.scalarSubgroup
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.scalarCentreInclusion
#print Feit.OddDOriginalFixedVolumeProjectorR59.scalarCentreInclusion
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.scalarGenerator
#print Feit.OddDOriginalFixedVolumeProjectorR59.scalarGenerator
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.commutator_is_scalar
#print Feit.OddDOriginalFixedVolumeProjectorR59.commutator_is_scalar
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.commutator_central
#print Feit.OddDOriginalFixedVolumeProjectorR59.commutator_central
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.noncentral_pairing
#print Feit.OddDOriginalFixedVolumeProjectorR59.noncentral_pairing
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.scalarImage
#print Feit.OddDOriginalFixedVolumeProjectorR59.scalarImage
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.scalarCharacter
#print Feit.OddDOriginalFixedVolumeProjectorR59.scalarCharacter
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.case_A_projector_dimension
#print Feit.OddDOriginalFixedVolumeProjectorR59.case_A_projector_dimension
feit_report_type Feit.OddDOriginalFixedVolumeProjectorR59.case_C_projector_dimension
#print Feit.OddDOriginalFixedVolumeProjectorR59.case_C_projector_dimension

-- No source structure is declared here; all eleven exports are stored values.

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarElement,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarSubgroup,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarCentreInclusion,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarGenerator,
      `Feit.OddDOriginalFixedVolumeProjectorR59.commutator_is_scalar,
      `Feit.OddDOriginalFixedVolumeProjectorR59.commutator_central,
      `Feit.OddDOriginalFixedVolumeProjectorR59.noncentral_pairing,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarImage,
      `Feit.OddDOriginalFixedVolumeProjectorR59.scalarCharacter,
      `Feit.OddDOriginalFixedVolumeProjectorR59.case_A_projector_dimension,
      `Feit.OddDOriginalFixedVolumeProjectorR59.case_C_projector_dimension] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalFixedVolumeProjectorR59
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
