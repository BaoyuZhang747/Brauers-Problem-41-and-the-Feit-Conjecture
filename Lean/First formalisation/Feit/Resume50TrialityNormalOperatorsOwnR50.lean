import Feit.AxiomGate
import Feit.TrialityOriginalNormalTranslationR50
import Feit.TrialityOriginalNormalDLR50
import Feit.TrialityNontoralOriginalOperatorMatchedR50

/-! First new-only audit of the original T3 normal-operator chain.
Thirteen selected values (six definitions), three gates/inventories, seven
limited direct-premise controls, eight qualified20k type reports and two
definition prints. Actual parents first. No ProductTrace or older scheme
audit replay. Stable G3 and varying V0 remain different varieties; only
the same normal-product series operators are compared by the precise
radical-independence input. Original source applicability remains explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalNormalTranslationR50.lowerPoint,
      `Feit.TrialityOriginalNormalTranslationR50.lowerPoint_fixed,
      `Feit.TrialityOriginalNormalTranslationR50.translationAction,
      `Feit.TrialityOriginalNormalTranslationR50.original_normal_translation,
      `Feit.TrialityOriginalNormalTranslationR50.original_normal_translation_trace,
      `Feit.TrialityOriginalNormalDLR50.lowerToB,
      `Feit.TrialityOriginalNormalDLR50.radicalOnLower,
      `Feit.TrialityOriginalNormalDLR50.imageOnLower,
      `Feit.TrialityOriginalNormalDLR50.radical_normalizes,
      `Feit.TrialityOriginalNormalDLR50.image_normalizes,
      `Feit.TrialityOriginalNormalDLR50.originalTranslation,
      `Feit.TrialityOriginalNormalDLR50.original_signed_normal_DL,
      `Feit.TrialityNontoralOriginalOperatorMatchedR50.original_nontoral_from_normal_operators] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalNormalTranslationR50
feit_assert_module_axioms Feit.TrialityOriginalNormalDLR50
feit_assert_module_axioms Feit.TrialityNontoralOriginalOperatorMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalTranslationR50.lowerPoint_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalTranslationR50.original_normal_translation
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalTranslationR50.original_normal_translation_trace
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalDLR50.radical_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalDLR50.image_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalDLR50.original_signed_normal_DL
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralOriginalOperatorMatchedR50.original_nontoral_from_normal_operators
feit_report_type Feit.TrialityOriginalNormalTranslationR50.lowerPoint_fixed
feit_report_type Feit.TrialityOriginalNormalTranslationR50.original_normal_translation
feit_report_type Feit.TrialityOriginalNormalTranslationR50.original_normal_translation_trace
feit_report_type Feit.TrialityOriginalNormalDLR50.radical_normalizes
feit_report_type Feit.TrialityOriginalNormalDLR50.image_normalizes
feit_report_type Feit.TrialityOriginalNormalDLR50.original_signed_normal_DL
feit_report_type Feit.TrialityNontoralOriginalOperatorMatchedR50.original_nontoral_from_normal_operators
feit_report_type Feit.TrialityOriginalNormalDLR50.originalTranslation
#print Feit.TrialityOriginalNormalTranslationR50.lowerPoint
#print Feit.TrialityOriginalNormalDLR50.originalTranslation

run_cmd do
  let environment ← getEnv
  for moduleName in #[
      `Feit.TrialityOriginalNormalTranslationR50,
      `Feit.TrialityOriginalNormalDLR50,
      `Feit.TrialityNontoralOriginalOperatorMatchedR50] do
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
