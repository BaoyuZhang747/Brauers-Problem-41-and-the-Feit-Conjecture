import Feit.AxiomGate
import Feit.OddDOriginalSpinRadicalThetaR58

/-! Focused first-own of the original Spin-radical/theta application. Eight stored
exports, three theorem controls, eight individual telescopes, the precise Prop
source structure/mk diagnostics, and full optional-value inventory. No inhabitant. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalSpinRadicalThetaR58.fixedSpin,
      `Feit.OddDOriginalSpinRadicalThetaR58.originalU,
      `Feit.OddDOriginalSpinRadicalThetaR58.rootWord,
      `Feit.OddDOriginalSpinRadicalThetaR58.radicalMap,
      `Feit.OddDOriginalSpinRadicalThetaR58.radicalMap_bijective,
      `Feit.OddDOriginalSpinRadicalThetaR58.theta,
      `Feit.OddDOriginalSpinRadicalThetaR58.theta_apply,
      `Feit.OddDOriginalSpinRadicalThetaR58.theta_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalSpinRadicalThetaR58
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalSpinRadicalThetaR58.radicalMap_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalSpinRadicalThetaR58.theta_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalSpinRadicalThetaR58.theta_field
feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.fixedSpin
#print Feit.OddDOriginalSpinRadicalThetaR58.fixedSpin
feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.originalU
#print Feit.OddDOriginalSpinRadicalThetaR58.originalU
feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.rootWord
#print Feit.OddDOriginalSpinRadicalThetaR58.rootWord
feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.radicalMap
#print Feit.OddDOriginalSpinRadicalThetaR58.radicalMap
feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.radicalMap_bijective
#print Feit.OddDOriginalSpinRadicalThetaR58.radicalMap_bijective
feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.theta
#print Feit.OddDOriginalSpinRadicalThetaR58.theta
feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.theta_apply
#print Feit.OddDOriginalSpinRadicalThetaR58.theta_apply
feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.theta_field
#print Feit.OddDOriginalSpinRadicalThetaR58.theta_field

feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.OriginalRootInput
feit_report_type Feit.OddDOriginalSpinRadicalThetaR58.OriginalRootInput.mk
#print Feit.OddDOriginalSpinRadicalThetaR58.OriginalRootInput

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalSpinRadicalThetaR58.fixedSpin,
      `Feit.OddDOriginalSpinRadicalThetaR58.originalU,
      `Feit.OddDOriginalSpinRadicalThetaR58.rootWord,
      `Feit.OddDOriginalSpinRadicalThetaR58.radicalMap,
      `Feit.OddDOriginalSpinRadicalThetaR58.radicalMap_bijective,
      `Feit.OddDOriginalSpinRadicalThetaR58.theta,
      `Feit.OddDOriginalSpinRadicalThetaR58.theta_apply,
      `Feit.OddDOriginalSpinRadicalThetaR58.theta_field] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalSpinRadicalThetaR58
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
