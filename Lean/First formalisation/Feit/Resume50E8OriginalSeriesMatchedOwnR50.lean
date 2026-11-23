import Feit.AxiomGate
import Feit.E8InvertedOriginalSeriesMatchedR50

/-! New-only exact-Irr local-source to series integration audit.
Raw source inhabitation and the initial/all-A branches remain separate.
No prior census, opposite construction or opposition-square audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E8InvertedOriginalSeriesMatchedR50.RawOppositeCase,
      `Feit.E8InvertedOriginalSeriesMatchedR50.RawOppositeCase.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_STRUCTURAL_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source/constructor type contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[
      `Feit.E8InvertedOriginalSeriesMatchedR50.RawOppositeCase.realize,
      `Feit.E8InvertedOriginalSeriesMatchedR50.e6_original_series_matched,
      `Feit.E8InvertedOriginalSeriesMatchedR50.d5_original_series_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedOriginalSeriesMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesMatchedR50.RawOppositeCase.realize
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesMatchedR50.e6_original_series_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSeriesMatchedR50.d5_original_series_matched
feit_report_type Feit.E8InvertedOriginalSeriesMatchedR50.RawOppositeCase
feit_report_type Feit.E8InvertedOriginalSeriesMatchedR50.RawOppositeCase.mk
feit_report_type Feit.E8InvertedOriginalSeriesMatchedR50.RawOppositeCase.realize
feit_report_type Feit.E8InvertedOriginalSeriesMatchedR50.e6_original_series_matched
feit_report_type Feit.E8InvertedOriginalSeriesMatchedR50.d5_original_series_matched
#print Feit.E8InvertedOriginalSeriesMatchedR50.RawOppositeCase.realize
#print Feit.E8InvertedOriginalSeriesMatchedR50.e6_original_series_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8InvertedOriginalSeriesMatchedR50] do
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
