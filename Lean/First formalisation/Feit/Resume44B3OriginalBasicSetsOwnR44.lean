import Feit.AxiomGate
import Feit.RationalSeriesInertiaUnramifiedR44
import Feit.B3FaithfulOriginalBasicSetsR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Only six declarations in the new shared B7 inertia and faithful caller modules. Printed types may abbreviate deep terms; structural checks inspect serialized expressions. -/

run_cmd do
  for declaration in #[`Feit.RationalSeriesInertiaUnramifiedR44.eigenroot_pow_order, `Feit.RationalSeriesInertiaUnramifiedR44.regular_coefficient_fixed, `Feit.RationalSeriesInertiaUnramifiedR44.series_inertia_fixed, `Feit.RationalSeriesInertiaUnramifiedR44.characterField_unramified, `Feit.RationalSeriesInertiaUnramifiedR44.unramified_from_original_series, `Feit.B3FaithfulOriginalBasicSetsR44.original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.RationalSeriesInertiaUnramifiedR44
feit_assert_module_axioms Feit.B3FaithfulOriginalBasicSetsR44

feit_assert_no_direct_conclusion_hypothesis Feit.RationalSeriesInertiaUnramifiedR44.eigenroot_pow_order
feit_report_type Feit.RationalSeriesInertiaUnramifiedR44.eigenroot_pow_order
feit_assert_no_direct_conclusion_hypothesis Feit.RationalSeriesInertiaUnramifiedR44.regular_coefficient_fixed
feit_report_type Feit.RationalSeriesInertiaUnramifiedR44.regular_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.RationalSeriesInertiaUnramifiedR44.series_inertia_fixed
feit_report_type Feit.RationalSeriesInertiaUnramifiedR44.series_inertia_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.RationalSeriesInertiaUnramifiedR44.characterField_unramified
feit_report_type Feit.RationalSeriesInertiaUnramifiedR44.characterField_unramified
feit_assert_no_direct_conclusion_hypothesis Feit.RationalSeriesInertiaUnramifiedR44.unramified_from_original_series
feit_report_type Feit.RationalSeriesInertiaUnramifiedR44.unramified_from_original_series
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulOriginalBasicSetsR44.original_realization
feit_report_type Feit.B3FaithfulOriginalBasicSetsR44.original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.RationalSeriesInertiaUnramifiedR44, `Feit.B3FaithfulOriginalBasicSetsR44] do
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
