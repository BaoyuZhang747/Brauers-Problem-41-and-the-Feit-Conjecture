import Feit.AxiomGate
import Feit.TrialityOriginalPrimaryAmbientR51

/-! First new-only audit of the original primary semidirect scheme action.
Thirteen stored values and the full module gate/inventory; no older audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalPrimaryAmbientR51.inner_compatibility,
      `Feit.TrialityOriginalPrimaryAmbientR51.ambientAction,
      `Feit.TrialityOriginalPrimaryAmbientR51.ambientAction_apply,
      `Feit.TrialityOriginalPrimaryAmbientR51.ambient_point,
      `Feit.TrialityOriginalPrimaryAmbientR51.ambient_conjugation,
      `Feit.TrialityOriginalPrimaryAmbientR51.ambient_inner,
      `Feit.TrialityOriginalPrimaryAmbientR51.ambient_commutes,
      `Feit.TrialityOriginalPrimaryAmbientR51.primaryPoints,
      `Feit.TrialityOriginalPrimaryAmbientR51.primaryAmbient,
      `Feit.TrialityOriginalPrimaryAmbientR51.primary_covariance,
      `Feit.TrialityOriginalPrimaryAmbientR51.primary_fixed,
      `Feit.TrialityOriginalPrimaryAmbientR51.primary_commutes,
      `Feit.TrialityOriginalPrimaryAmbientR51.primary_inner] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalPrimaryAmbientR51
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.inner_compatibility
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.ambientAction_apply
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.ambient_point
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.ambient_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.ambient_inner
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.ambient_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.primary_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.primary_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.primary_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryAmbientR51.primary_inner
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.inner_compatibility
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.ambientAction
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.ambientAction_apply
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.ambient_point
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.ambient_conjugation
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.ambient_inner
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.ambient_commutes
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.primaryPoints
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.primaryAmbient
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.primary_covariance
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.primary_fixed
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.primary_commutes
feit_report_type Feit.TrialityOriginalPrimaryAmbientR51.primary_inner
#print Feit.TrialityOriginalPrimaryAmbientR51.ambientAction
#print Feit.TrialityOriginalPrimaryAmbientR51.primary_covariance
#print Feit.TrialityOriginalPrimaryAmbientR51.primary_inner

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalPrimaryAmbientR51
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
