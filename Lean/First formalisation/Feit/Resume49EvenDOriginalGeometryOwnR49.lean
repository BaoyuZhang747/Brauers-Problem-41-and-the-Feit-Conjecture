import Feit.AxiomGate
import Feit.EvenDOriginalNormDefectR49
import Feit.EvenDOriginalSeriesRootR49
import Feit.EvenDOriginalEigenWeightsR49
import Feit.EvenDOriginalRootSupportR49

/-! New-only original D5 norm/series correction and D1 signed zero-root
calculation. Five selected values/limited controls, four module gates and
inventories, four qualified type reports. Actual spectral/cocharacter/Levi
and series-lift/F-rational source applications stay separate. Whole even-D
promotion remains held; no earlier native proof or audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalNormDefectR49.finite_root_period,
    `Feit.EvenDOriginalNormDefectR49.original_norm_in_Levi,
    `Feit.EvenDOriginalSeriesRootR49.exists_original_series_root,
    `Feit.EvenDOriginalEigenWeightsR49.original_eigenvalue_weights,
    `Feit.EvenDOriginalRootSupportR49.original_proper_zero_root_weights] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalNormDefectR49
feit_assert_module_axioms Feit.EvenDOriginalSeriesRootR49
feit_assert_module_axioms Feit.EvenDOriginalEigenWeightsR49
feit_assert_module_axioms Feit.EvenDOriginalRootSupportR49
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalNormDefectR49.finite_root_period
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalNormDefectR49.original_norm_in_Levi
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSeriesRootR49.exists_original_series_root
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalEigenWeightsR49.original_eigenvalue_weights
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRootSupportR49.original_proper_zero_root_weights
feit_report_type Feit.EvenDOriginalNormDefectR49.original_norm_in_Levi
feit_report_type Feit.EvenDOriginalSeriesRootR49.exists_original_series_root
feit_report_type Feit.EvenDOriginalEigenWeightsR49.original_eigenvalue_weights
feit_report_type Feit.EvenDOriginalRootSupportR49.original_proper_zero_root_weights

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.EvenDOriginalNormDefectR49,
    `Feit.EvenDOriginalSeriesRootR49,
    `Feit.EvenDOriginalEigenWeightsR49,
    `Feit.EvenDOriginalRootSupportR49] do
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
