import Feit.AxiomGate
import Feit.TrialityOriginalRootActorSubgroupR49
import Feit.TrialityOriginalCyclicActorR49
import Feit.TrialityOriginalCyclicDataR49

/-! New-only original root subgroup, actor and exact source-data connection.
Seventeen selected values, four packet type checks, three module gates and
inventories, eight limited direct controls and nine qualified20k type reports.
The internally pair-taking actor realization supplies no independent source
credit. The packet is constructed from raw original data; Dm applies to its
same lower and corrected word. Precise original source and finite-properness
applications remain separate. No prior checked audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityOriginalRootActorSubgroupR49.finite_root_subgroup,
    `Feit.TrialityOriginalRootActorSubgroupR49.finite_root_selected_subgroup,
    `Feit.TrialityOriginalRootActorSubgroupR49.exists_original_selected_root,
    `Feit.TrialityOriginalCyclicActorR49.ambientMap,
    `Feit.TrialityOriginalCyclicActorR49.ambientMap_injective,
    `Feit.TrialityOriginalCyclicActorR49.action_map,
    `Feit.TrialityOriginalCyclicActorR49.action_range_eq,
    `Feit.TrialityOriginalCyclicActorR49.generator_fixed,
    `Feit.TrialityOriginalCyclicActorR49.normal_invariant,
    `Feit.TrialityOriginalCyclicActorR49.centralizer_bot,
    `Feit.TrialityOriginalCyclicActorR49.action_image,
    `Feit.TrialityOriginalCyclicActorR49.realization,
    `Feit.TrialityOriginalCyclicActorR49.realization_alpha,
    `Feit.TrialityOriginalCyclicDataR49.original_theta_lower_data,
    `Feit.TrialityOriginalCyclicDataR49.original_lower_data,
    `Feit.TrialityOriginalCyclicDataR49.original_data,
    `Feit.TrialityOriginalCyclicDataR49.original_coprime_full_stabilizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[`Feit.TrialityOriginalCyclicDataR49.OriginalLowerData,
      `Feit.TrialityOriginalCyclicDataR49.OriginalLowerData.mk,
      `Feit.TrialityOriginalCyclicDataR49.OriginalData,
      `Feit.TrialityOriginalCyclicDataR49.OriginalData.mk] do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected packet type contains a placeholder: {declaration}"
    logInfo m!"FEIT_SELECTED_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"

feit_assert_module_axioms Feit.TrialityOriginalRootActorSubgroupR49
feit_assert_module_axioms Feit.TrialityOriginalCyclicActorR49
feit_assert_module_axioms Feit.TrialityOriginalCyclicDataR49
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRootActorSubgroupR49.finite_root_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRootActorSubgroupR49.finite_root_selected_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRootActorSubgroupR49.exists_original_selected_root
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCyclicActorR49.generator_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCyclicActorR49.normal_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCyclicActorR49.centralizer_bot
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCyclicActorR49.action_image
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCyclicDataR49.original_coprime_full_stabilizer
feit_report_type Feit.TrialityOriginalRootActorSubgroupR49.exists_original_selected_root
feit_report_type Feit.TrialityOriginalCyclicActorR49.generator_fixed
feit_report_type Feit.TrialityOriginalCyclicActorR49.action_image
feit_report_type Feit.TrialityOriginalCyclicDataR49.OriginalLowerData.mk
feit_report_type Feit.TrialityOriginalCyclicDataR49.original_theta_lower_data
feit_report_type Feit.TrialityOriginalCyclicDataR49.original_lower_data
feit_report_type Feit.TrialityOriginalCyclicDataR49.OriginalData.mk
feit_report_type Feit.TrialityOriginalCyclicDataR49.original_data
feit_report_type Feit.TrialityOriginalCyclicDataR49.original_coprime_full_stabilizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalRootActorSubgroupR49,
    `Feit.TrialityOriginalCyclicActorR49,
    `Feit.TrialityOriginalCyclicDataR49] do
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
