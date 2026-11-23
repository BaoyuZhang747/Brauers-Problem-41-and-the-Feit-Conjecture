import Feit.AxiomGate
import Feit.E6OriginalSplitCoverModelsR47
import Feit.E6OriginalSplitCoverMatchedR48
import Feit.E6OriginalSplitCoverConclusionsR48

/-! First focused controls for the four new same-cover split modules.
The model and matched endpoints use the same coveringSeries selector;
the selector definition and its exact character/count lemmas are inspected.
existing parents are reused without repeating earlier audits. Printing
FullAutConclusion retains the actual chosen coefficient-field model.
Precise source applicability remains a separate recorded obligation. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6OriginalCoverSelectorGenericR48.selectedSource,
      `Feit.E6OriginalCoverSelectorGenericR48.selectedSource_eq,
      `Feit.E6OriginalCoverSelectorGenericR48.selectedSource_character,
      `Feit.E6OriginalCoverSelectorGenericR48.selectedSource_subpacket_card,
      `Feit.E6OriginalSplitCoverModelsR47.original_split_cover_models,
      `Feit.E6OriginalSplitCoverMatchedR48.original_split_cover_matched,
      `Feit.E6OriginalSplitCoverConclusionsR48.original_split_cover_conclusions] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6OriginalCoverSelectorGenericR48
feit_assert_module_axioms Feit.E6OriginalSplitCoverModelsR47
feit_assert_module_axioms Feit.E6OriginalSplitCoverMatchedR48
feit_assert_module_axioms Feit.E6OriginalSplitCoverConclusionsR48
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverSelectorGenericR48.selectedSource_eq
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverSelectorGenericR48.selectedSource_character
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverSelectorGenericR48.selectedSource_subpacket_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalSplitCoverModelsR47.original_split_cover_models
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalSplitCoverMatchedR48.original_split_cover_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalSplitCoverConclusionsR48.original_split_cover_conclusions
feit_report_type Feit.E6OriginalSplitCoverModelsR47.original_split_cover_models
feit_report_type Feit.E6OriginalSplitCoverMatchedR48.original_split_cover_matched
feit_report_type Feit.E6OriginalSplitCoverConclusionsR48.original_split_cover_conclusions
feit_report_type Feit.E6OriginalCoverSelectorGenericR48.selectedSource_character
feit_report_type Feit.E6OriginalCoverSelectorGenericR48.selectedSource_subpacket_card
#print Feit.E6OriginalCoverSelectorGenericR48.selectedSource
#print Feit.E6OriginalSplitFullAutR46.FullAutConclusion

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6OriginalCoverSelectorGenericR48,
      `Feit.E6OriginalSplitCoverModelsR47,
      `Feit.E6OriginalSplitCoverMatchedR48,
      `Feit.E6OriginalSplitCoverConclusionsR48] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
