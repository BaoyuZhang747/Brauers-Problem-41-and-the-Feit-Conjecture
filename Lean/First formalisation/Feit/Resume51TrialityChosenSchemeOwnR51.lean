import Feit.AxiomGate
import Feit.TrialityOriginalStableRadicalActionR51
import Feit.TrialityOriginalChosenSchemeR51

/-! First new-only stored-value audit of the same-choice radical and image
actions and primitive scheme-data assembly. Thirteen values, two complete
module gates/inventories, seven necessary direct-conclusion controls and
bounded type/body diagnostics. Actual mathematical parents are required;
no original source inhabitant or whole triality conclusion is asserted. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalStableRadicalActionR51.selected_image,
      `Feit.TrialityOriginalStableRadicalActionR51.radicalEnd,
      `Feit.TrialityOriginalStableRadicalActionR51.radicalEnd_square,
      `Feit.TrialityOriginalStableRadicalActionR51.radicalEnd_inverse,
      `Feit.TrialityOriginalStableRadicalActionR51.radicalAut,
      `Feit.TrialityOriginalStableRadicalActionR51.radicalAction,
      `Feit.TrialityOriginalStableRadicalActionR51.radicalAction_square,
      `Feit.TrialityOriginalStableRadicalActionR51.image_source_square,
      `Feit.TrialityOriginalStableRadicalActionR51.imageAction,
      `Feit.TrialityOriginalStableRadicalActionR51.imageAction_square,
      `Feit.TrialityOriginalChosenSchemeR51.imageStep,
      `Feit.TrialityOriginalChosenSchemeR51.imageStep_square,
      `Feit.TrialityOriginalChosenSchemeR51.originalChosenScheme] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalStableRadicalActionR51
feit_assert_module_axioms Feit.TrialityOriginalChosenSchemeR51
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalStableRadicalActionR51.selected_image
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalStableRadicalActionR51.radicalEnd_square
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalStableRadicalActionR51.radicalEnd_inverse
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalStableRadicalActionR51.radicalAction_square
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalStableRadicalActionR51.image_source_square
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalStableRadicalActionR51.imageAction_square
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalChosenSchemeR51.imageStep_square
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.selected_image
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.radicalEnd
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.radicalEnd_square
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.radicalEnd_inverse
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.radicalAut
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.radicalAction
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.radicalAction_square
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.image_source_square
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.imageAction
feit_report_type Feit.TrialityOriginalStableRadicalActionR51.imageAction_square
feit_report_type Feit.TrialityOriginalChosenSchemeR51.imageStep
feit_report_type Feit.TrialityOriginalChosenSchemeR51.imageStep_square
feit_report_type Feit.TrialityOriginalChosenSchemeR51.originalChosenScheme
#print Feit.TrialityOriginalStableRadicalActionR51.radicalAction
#print Feit.TrialityOriginalStableRadicalActionR51.imageAction
#print Feit.TrialityOriginalChosenSchemeR51.imageStep
#print Feit.TrialityOriginalChosenSchemeR51.originalChosenScheme

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalStableRadicalActionR51, `Feit.TrialityOriginalChosenSchemeR51] do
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
