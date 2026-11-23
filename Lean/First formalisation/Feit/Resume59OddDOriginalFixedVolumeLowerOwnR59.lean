import Feit.AxiomGate
import Feit.OddDOriginalFixedVolumeLowerR59

/-! Focused first-own of the original fixed-volume lower-action application. Seven
stored exports, four theorem controls, seven individual telescopes and full
optional-value inventory. SAME original data and all private/generated values. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalFixedVolumeLowerR59.baseRadicalMap,
      `Feit.OddDOriginalFixedVolumeLowerR59.normalizerMap,
      `Feit.OddDOriginalFixedVolumeLowerR59.theta_invariant,
      `Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion,
      `Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion_apply,
      `Feit.OddDOriginalFixedVolumeLowerR59.case_A_projector_dimension,
      `Feit.OddDOriginalFixedVolumeLowerR59.case_C_projector_dimension] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalFixedVolumeLowerR59
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeLowerR59.theta_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeLowerR59.case_A_projector_dimension
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedVolumeLowerR59.case_C_projector_dimension
feit_report_type Feit.OddDOriginalFixedVolumeLowerR59.baseRadicalMap
#print Feit.OddDOriginalFixedVolumeLowerR59.baseRadicalMap
feit_report_type Feit.OddDOriginalFixedVolumeLowerR59.normalizerMap
#print Feit.OddDOriginalFixedVolumeLowerR59.normalizerMap
feit_report_type Feit.OddDOriginalFixedVolumeLowerR59.theta_invariant
#print Feit.OddDOriginalFixedVolumeLowerR59.theta_invariant
feit_report_type Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion
#print Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion
feit_report_type Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion_apply
#print Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion_apply
feit_report_type Feit.OddDOriginalFixedVolumeLowerR59.case_A_projector_dimension
#print Feit.OddDOriginalFixedVolumeLowerR59.case_A_projector_dimension
feit_report_type Feit.OddDOriginalFixedVolumeLowerR59.case_C_projector_dimension
#print Feit.OddDOriginalFixedVolumeLowerR59.case_C_projector_dimension

-- No source structure is declared here; all seven exports are stored values.

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalFixedVolumeLowerR59.baseRadicalMap,
      `Feit.OddDOriginalFixedVolumeLowerR59.normalizerMap,
      `Feit.OddDOriginalFixedVolumeLowerR59.theta_invariant,
      `Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion,
      `Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion_apply,
      `Feit.OddDOriginalFixedVolumeLowerR59.case_A_projector_dimension,
      `Feit.OddDOriginalFixedVolumeLowerR59.case_C_projector_dimension] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalFixedVolumeLowerR59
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
