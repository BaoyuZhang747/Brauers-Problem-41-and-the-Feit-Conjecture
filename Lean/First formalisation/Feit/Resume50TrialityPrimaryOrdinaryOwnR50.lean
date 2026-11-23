import Feit.AxiomGate
import Feit.TrialityOriginalPrimaryOrdinaryR50
import Feit.TrialityNontoralOriginalOrdinaryMatchedR50

/-! First new-only original ordinary-series coordinate audit. Nine stored
values (four definitions), two strict module gates/full inventories, five
limited direct-conclusion controls and qualified 20k type reports. Both
mathematical parents must actually pass before first admission. Original
normalizer/order/normal-operator audits are not replayed. Ordinary and
radical source interpretation remains separate from coordinate transport. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalPrimaryOrdinaryR50.originalLabel,
      `Feit.TrialityOriginalPrimaryOrdinaryR50.primarySeries,
      `Feit.TrialityOriginalPrimaryOrdinaryR50.originalPoint,
      `Feit.TrialityOriginalPrimaryOrdinaryR50.ordinary,
      `Feit.TrialityOriginalPrimaryOrdinaryR50.original_selected_label,
      `Feit.TrialityOriginalPrimaryOrdinaryR50.original_selected_series,
      `Feit.TrialityOriginalPrimaryOrdinaryR50.original_upper_value,
      `Feit.TrialityOriginalPrimaryOrdinaryR50.original_selected_ordinary,
      `Feit.TrialityNontoralOriginalOrdinaryMatchedR50.original_nontoral_from_original_ordinary] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalPrimaryOrdinaryR50
feit_assert_module_axioms Feit.TrialityNontoralOriginalOrdinaryMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryOrdinaryR50.original_selected_label
feit_report_type Feit.TrialityOriginalPrimaryOrdinaryR50.original_selected_label
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryOrdinaryR50.original_selected_series
feit_report_type Feit.TrialityOriginalPrimaryOrdinaryR50.original_selected_series
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryOrdinaryR50.original_upper_value
feit_report_type Feit.TrialityOriginalPrimaryOrdinaryR50.original_upper_value
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimaryOrdinaryR50.original_selected_ordinary
feit_report_type Feit.TrialityOriginalPrimaryOrdinaryR50.original_selected_ordinary
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralOriginalOrdinaryMatchedR50.original_nontoral_from_original_ordinary
feit_report_type Feit.TrialityNontoralOriginalOrdinaryMatchedR50.original_nontoral_from_original_ordinary

#print Feit.TrialityOriginalPrimaryOrdinaryR50.originalLabel
#print Feit.TrialityOriginalPrimaryOrdinaryR50.ordinary

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalPrimaryOrdinaryR50, `Feit.TrialityNontoralOriginalOrdinaryMatchedR50] do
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
