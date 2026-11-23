import Feit.AxiomGate
import Feit.TrialityOriginalParabolicCountsR50
import Feit.TrialityOriginalCountedRadicalR50

/-! New-only original T3 incidence counts. Twelve stored values, eight limited controls, two module gates/inventories and eight qualified20k reports. Exact Weyl/chamber/Levi/ray/product interpretation remains separate; no old fixedpoint or root proof replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalParabolicCountsR50.rootIncidence,
      `Feit.TrialityOriginalParabolicCountsR50.rootIncidenceEquiv,
      `Feit.TrialityOriginalParabolicCountsR50.original_root_incidence_card,
      `Feit.TrialityOriginalParabolicCountsR50.original_a1_parabolics_card,
      `Feit.TrialityOriginalParabolicCountsR50.LineRay,
      `Feit.TrialityOriginalParabolicCountsR50.lineRayEquiv,
      `Feit.TrialityOriginalParabolicCountsR50.lineRay_card,
      `Feit.TrialityOriginalParabolicCountsR50.original_a1three_parabolics_card,
      `Feit.TrialityOriginalParabolicCountsR50.original_a1_rotated_count,
      `Feit.TrialityOriginalParabolicCountsR50.original_a1three_rotated_count,
      `Feit.TrialityOriginalCountedRadicalR50.original_a1_stable_radical,
      `Feit.TrialityOriginalCountedRadicalR50.original_a1three_stable_radical] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalParabolicCountsR50
feit_assert_module_axioms Feit.TrialityOriginalCountedRadicalR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalParabolicCountsR50.original_root_incidence_card
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalParabolicCountsR50.original_a1_parabolics_card
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalParabolicCountsR50.lineRay_card
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalParabolicCountsR50.original_a1three_parabolics_card
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalParabolicCountsR50.original_a1_rotated_count
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalParabolicCountsR50.original_a1three_rotated_count
feit_report_type Feit.TrialityOriginalParabolicCountsR50.original_root_incidence_card
feit_report_type Feit.TrialityOriginalParabolicCountsR50.original_a1_parabolics_card
feit_report_type Feit.TrialityOriginalParabolicCountsR50.lineRay_card
feit_report_type Feit.TrialityOriginalParabolicCountsR50.original_a1three_parabolics_card
feit_report_type Feit.TrialityOriginalParabolicCountsR50.original_a1_rotated_count
feit_report_type Feit.TrialityOriginalParabolicCountsR50.original_a1three_rotated_count
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCountedRadicalR50.original_a1_stable_radical
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCountedRadicalR50.original_a1three_stable_radical
feit_report_type Feit.TrialityOriginalCountedRadicalR50.original_a1_stable_radical
feit_report_type Feit.TrialityOriginalCountedRadicalR50.original_a1three_stable_radical

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalParabolicCountsR50, `Feit.TrialityOriginalCountedRadicalR50] do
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
