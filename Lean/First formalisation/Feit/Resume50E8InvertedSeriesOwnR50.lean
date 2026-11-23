import Feit.AxiomGate
import Feit.OriginalHCSeriesExhaustionR50
import Feit.E8InvertedOriginalSeriesR50

/-! New-only two-module HC census audit. The D5 partition aliases are owned
and audited by TYPEA separately. No historical census or E7 audit replay.
Concrete source applicability and the full manuscript conclusion are separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OriginalHCSeriesExhaustionR50.Source,
      `Feit.OriginalHCSeriesExhaustionR50.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_STRUCTURAL_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source/constructor type contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[
      `Feit.OriginalHCSeriesExhaustionR50.Source.actualMap,
      `Feit.OriginalHCSeriesExhaustionR50.Source.actualMap_injective,
      `Feit.OriginalHCSeriesExhaustionR50.Source.actualMap_bijective,
      `Feit.OriginalHCSeriesExhaustionR50.Source.actualEquiv,
      `Feit.OriginalHCSeriesExhaustionR50.Source.selectedLabel,
      `Feit.OriginalHCSeriesExhaustionR50.Source.selected_character,
      `Feit.OriginalHCSeriesExhaustionR50.Source.selected_trace,
      `Feit.OriginalHCSeriesExhaustionR50.Source.selected_support,
      `Feit.OriginalHCSeriesExhaustionR50.Source.original_exhaustion,
      `Feit.OriginalHCSeriesExhaustionR50.Source.original_series_eq,
      `Feit.OriginalHCSeriesExhaustionR50.Source.original_property,
      `Feit.OriginalHCSeriesExhaustionR50.Source.original_card,
      `Feit.E8InvertedOriginalSeriesR50.support_separation,
      `Feit.E8InvertedOriginalSeriesR50.e6Size,
      `Feit.E8InvertedOriginalSeriesR50.e6_hc_cards,
      `Feit.E8InvertedOriginalSeriesR50.e6_hc_total,
      `Feit.E8InvertedOriginalSeriesR50.e6_central_total,
      `Feit.E8InvertedOriginalSeriesR50.e6_card_equality,
      `Feit.E8InvertedOriginalSeriesR50.e6Source,
      `Feit.E8InvertedOriginalSeriesR50.e6_bijective,
      `Feit.E8InvertedOriginalSeriesR50.e6Selected,
      `Feit.E8InvertedOriginalSeriesR50.e6_selected_character,
      `Feit.E8InvertedOriginalSeriesR50.e6_original_exhaustion,
      `Feit.E8InvertedOriginalSeriesR50.e6_support_cards,
      `Feit.E8InvertedOriginalSeriesR50.e6_original_property,
      `Feit.E8InvertedOriginalSeriesR50.D5HCLabel,
      `Feit.E8InvertedOriginalSeriesR50.d5_hc_cards,
      `Feit.E8InvertedOriginalSeriesR50.d5_hc_total,
      `Feit.E8InvertedOriginalSeriesR50.d5_central_total,
      `Feit.E8InvertedOriginalSeriesR50.d5_card_equality,
      `Feit.E8InvertedOriginalSeriesR50.d5Source,
      `Feit.E8InvertedOriginalSeriesR50.d5_bijective,
      `Feit.E8InvertedOriginalSeriesR50.d5Selected,
      `Feit.E8InvertedOriginalSeriesR50.d5_selected_character,
      `Feit.E8InvertedOriginalSeriesR50.d5_original_exhaustion,
      `Feit.E8InvertedOriginalSeriesR50.d5_support_cards,
      `Feit.E8InvertedOriginalSeriesR50.d5_original_property] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OriginalHCSeriesExhaustionR50
feit_assert_module_axioms Feit.E8InvertedOriginalSeriesR50
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalHCSeriesExhaustionR50.Source.actualMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalHCSeriesExhaustionR50.Source.actualMap_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalHCSeriesExhaustionR50.Source.selected_character
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalHCSeriesExhaustionR50.Source.selected_trace
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalHCSeriesExhaustionR50.Source.selected_support
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalHCSeriesExhaustionR50.Source.original_exhaustion
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalHCSeriesExhaustionR50.Source.original_series_eq
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalHCSeriesExhaustionR50.Source.original_property
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalHCSeriesExhaustionR50.Source.original_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.support_separation
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.e6_hc_cards
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.e6_hc_total
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.e6_central_total
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.e6_card_equality
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.e6_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.e6_selected_character
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.e6_original_exhaustion
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.e6_support_cards
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.e6_original_property
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.d5_hc_cards
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.d5_hc_total
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.d5_central_total
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.d5_card_equality
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.d5_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.d5_selected_character
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.d5_original_exhaustion
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.d5_support_cards
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesR50.d5_original_property
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.mk
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.actualMap_injective
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.actualMap_bijective
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.selected_character
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.selected_trace
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.selected_support
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.original_exhaustion
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.original_series_eq
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.original_property
feit_report_type Feit.OriginalHCSeriesExhaustionR50.Source.original_card
feit_report_type Feit.E8InvertedOriginalSeriesR50.support_separation
feit_report_type Feit.E8InvertedOriginalSeriesR50.e6_hc_cards
feit_report_type Feit.E8InvertedOriginalSeriesR50.e6_hc_total
feit_report_type Feit.E8InvertedOriginalSeriesR50.e6_central_total
feit_report_type Feit.E8InvertedOriginalSeriesR50.e6_card_equality
feit_report_type Feit.E8InvertedOriginalSeriesR50.e6_bijective
feit_report_type Feit.E8InvertedOriginalSeriesR50.e6_selected_character
feit_report_type Feit.E8InvertedOriginalSeriesR50.e6_original_exhaustion
feit_report_type Feit.E8InvertedOriginalSeriesR50.e6_support_cards
feit_report_type Feit.E8InvertedOriginalSeriesR50.e6_original_property
feit_report_type Feit.E8InvertedOriginalSeriesR50.d5_hc_cards
feit_report_type Feit.E8InvertedOriginalSeriesR50.d5_hc_total
feit_report_type Feit.E8InvertedOriginalSeriesR50.d5_central_total
feit_report_type Feit.E8InvertedOriginalSeriesR50.d5_card_equality
feit_report_type Feit.E8InvertedOriginalSeriesR50.d5_bijective
feit_report_type Feit.E8InvertedOriginalSeriesR50.d5_selected_character
feit_report_type Feit.E8InvertedOriginalSeriesR50.d5_original_exhaustion
feit_report_type Feit.E8InvertedOriginalSeriesR50.d5_support_cards
feit_report_type Feit.E8InvertedOriginalSeriesR50.d5_original_property
#print Feit.OriginalHCSeriesExhaustionR50.Source.actualMap_bijective
#print Feit.E8InvertedOriginalSeriesR50.d5_original_exhaustion

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OriginalHCSeriesExhaustionR50,
      `Feit.E8InvertedOriginalSeriesR50] do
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
