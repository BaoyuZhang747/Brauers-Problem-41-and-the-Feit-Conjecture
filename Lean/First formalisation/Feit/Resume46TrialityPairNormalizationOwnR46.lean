import Feit.AxiomGate
import Feit.TrialityCoprimeOriginalPairSeedR45
import Feit.TrialityCoprimeOriginalPairCharacterR45
import Feit.TrialityCoprimeOriginalPairNormalizationR46
import Feit.TrialityOriginalPairStructureR46
import Feit.TrialityOriginalThetaNormalizationR46

/-! Five new original triality pair/normalization modules only. Fourteen
proposition controls and one serialized action-data check, five qualified
reports and five module inventories. No prior audit replay. Printed types
may elide; direct-premise controls are limited and do not prove original
source applicability or a whole triality conclusion. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityCoprimeOriginalPairSeedR45.originalUpper_inl,
    `Feit.TrialityCoprimeOriginalPairSeedR45.lower_inner,
    `Feit.TrialityCoprimeOriginalPairSeedR45.levi_point_mem,
    `Feit.TrialityCoprimeOriginalPairSeedR45.levi_points_in_pair,
    `Feit.TrialityCoprimeOriginalPairSeedR45.initial_word_in_pair,
    `Feit.TrialityCoprimeOriginalPairSeedR45.normal_pair_in_fixed_image,
    `Feit.TrialityCoprimeOriginalPairCharacterR45.original_upper_fixed,
    `Feit.TrialityCoprimeOriginalPairCharacterR45.fixed_theta_in_series_pair,
    `Feit.TrialityCoprimeOriginalPairCharacterR45.series_pair_fixes_theta,
    `Feit.TrialityCoprimeOriginalPairCharacterR45.original_theta_pair_equality,
    `Feit.TrialityCoprimeOriginalPairNormalizationR46.exists_original_pair_normalization,
    `Feit.TrialityOriginalPairStructureR46.original_pair_structure,
    `Feit.TrialityOriginalPairStructureR46.original_theta_pair_structure,
    `Feit.TrialityOriginalThetaNormalizationR46.exists_original_theta_normalization,
    `Feit.TrialityCoprimeOriginalPairSeedR45.originalUpper] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityCoprimeOriginalPairSeedR45
feit_assert_module_axioms Feit.TrialityCoprimeOriginalPairCharacterR45
feit_assert_module_axioms Feit.TrialityCoprimeOriginalPairNormalizationR46
feit_assert_module_axioms Feit.TrialityOriginalPairStructureR46
feit_assert_module_axioms Feit.TrialityOriginalThetaNormalizationR46

feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairSeedR45.originalUpper_inl
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairSeedR45.lower_inner
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairSeedR45.levi_point_mem
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairSeedR45.levi_points_in_pair
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairSeedR45.initial_word_in_pair
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairSeedR45.normal_pair_in_fixed_image
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairCharacterR45.original_upper_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairCharacterR45.fixed_theta_in_series_pair
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairCharacterR45.series_pair_fixes_theta
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairCharacterR45.original_theta_pair_equality
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalPairNormalizationR46.exists_original_pair_normalization

feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPairStructureR46.original_pair_structure
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPairStructureR46.original_theta_pair_structure

feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalThetaNormalizationR46.exists_original_theta_normalization

-- originalUpper is an action-valued definition; logical conclusion gate is inapplicable.
feit_report_type Feit.TrialityCoprimeOriginalPairSeedR45.initial_word_in_pair
feit_report_type Feit.TrialityCoprimeOriginalPairCharacterR45.original_theta_pair_equality
feit_report_type Feit.TrialityCoprimeOriginalPairNormalizationR46.exists_original_pair_normalization
feit_report_type Feit.TrialityOriginalPairStructureR46.original_theta_pair_structure
feit_report_type Feit.TrialityOriginalThetaNormalizationR46.exists_original_theta_normalization

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.TrialityCoprimeOriginalPairSeedR45,
    `Feit.TrialityCoprimeOriginalPairCharacterR45,
    `Feit.TrialityCoprimeOriginalPairNormalizationR46,
    `Feit.TrialityOriginalPairStructureR46,
    `Feit.TrialityOriginalThetaNormalizationR46] do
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
