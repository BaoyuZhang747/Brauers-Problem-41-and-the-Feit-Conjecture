import Feit.AxiomGate
import Feit.TrialityA2OriginalOddSeriesMatchedR49
import Feit.TrialityA2OriginalEvenSeriesMatchedR49

/-! First new-only audit of the literal T4 parameter/series deductions and
both original matched callers. Same sources/characters are preserved;
primitive parameter, geometric and published covariance applications remain
explicit. No previous T4 source, pair or full-actor proof/audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityA2OriginalParameterR49.original_parameter_order_three,
    `Feit.TrialityA2OriginalParameterR49.unit_power_alternative,
    `Feit.TrialityA2OriginalParameterR49.original_power_series,
    `Feit.TrialityA2OriginalSeriesR49.SeriesInput.galois_series,
    `Feit.TrialityA2OriginalSeriesR49.SeriesInput.actor_series,
    `Feit.TrialityA2OriginalSeriesR49.SeriesInput.original_rational_invariant,
    `Feit.TrialityA2OriginalSeriesR49.RawEvenSource.parameter_order,
    `Feit.TrialityA2OriginalSeriesR49.RawEvenSource.eta_order,
    `Feit.TrialityA2OriginalSeriesR49.RawEvenSource.toSource,
    `Feit.TrialityA2OriginalOddSeriesMatchedR49.original_odd_from_parameter_series,
    `Feit.TrialityA2OriginalEvenSeriesMatchedR49.original_even_from_parameter_series] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

  for declaration in #[`Feit.TrialityA2OriginalSeriesR49.SeriesInput,
      `Feit.TrialityA2OriginalSeriesR49.SeriesInput.mk,
      `Feit.TrialityA2OriginalSeriesR49.RawEvenSource,
      `Feit.TrialityA2OriginalSeriesR49.RawEvenSource.mk] do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source type contains a placeholder: {declaration}"
    logInfo m!"FEIT_SELECTED_TYPE_CLEAN {declaration}"

feit_assert_module_axioms Feit.TrialityA2OriginalParameterR49
feit_assert_module_axioms Feit.TrialityA2OriginalSeriesR49
feit_assert_module_axioms Feit.TrialityA2OriginalOddSeriesMatchedR49
feit_assert_module_axioms Feit.TrialityA2OriginalEvenSeriesMatchedR49
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalParameterR49.original_parameter_order_three
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalParameterR49.unit_power_alternative
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalParameterR49.original_power_series
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalSeriesR49.SeriesInput.galois_series
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalSeriesR49.SeriesInput.actor_series
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalSeriesR49.SeriesInput.original_rational_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalSeriesR49.RawEvenSource.parameter_order
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalSeriesR49.RawEvenSource.eta_order
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalOddSeriesMatchedR49.original_odd_from_parameter_series
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalEvenSeriesMatchedR49.original_even_from_parameter_series
feit_report_type Feit.TrialityA2OriginalParameterR49.original_parameter_order_three
feit_report_type Feit.TrialityA2OriginalSeriesR49.SeriesInput.mk
feit_report_type Feit.TrialityA2OriginalSeriesR49.RawEvenSource.mk
feit_report_type Feit.TrialityA2OriginalOddSeriesMatchedR49.original_odd_from_parameter_series
feit_report_type Feit.TrialityA2OriginalEvenSeriesMatchedR49.original_even_from_parameter_series

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityA2OriginalParameterR49,
      `Feit.TrialityA2OriginalSeriesR49,
      `Feit.TrialityA2OriginalOddSeriesMatchedR49,
      `Feit.TrialityA2OriginalEvenSeriesMatchedR49] do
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
