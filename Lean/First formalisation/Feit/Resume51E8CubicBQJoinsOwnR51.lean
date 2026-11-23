import Feit.AxiomGate
import Feit.E8CubicOriginalNormConjugacyR51
import Feit.E8CubicOriginalNormalizerPowerR51
import Feit.E8CubicOriginalBQCancellationR51

/-! First focused audit of the three new original b(Q) joins only.
Every exact mathematical parent must pass before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalNormConjugacyR51.original_torus_coset_conjugacy,
    `Feit.E8CubicOriginalNormConjugacyR51.original_torus_coset_character_eq,
    `Feit.E8CubicOriginalNormalizerPowerR51.original_weyl_inverse_power,
    `Feit.E8CubicOriginalNormalizerPowerR51.original_norm_normalizer_covariance,
    `Feit.E8CubicOriginalBQCancellationR51.original_bQ_one] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalNormConjugacyR51
feit_assert_module_axioms Feit.E8CubicOriginalNormalizerPowerR51
feit_assert_module_axioms Feit.E8CubicOriginalBQCancellationR51
feit_report_type Feit.E8CubicOriginalNormConjugacyR51.original_torus_coset_conjugacy
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalNormConjugacyR51.original_torus_coset_conjugacy
feit_report_type Feit.E8CubicOriginalNormConjugacyR51.original_torus_coset_character_eq
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalNormConjugacyR51.original_torus_coset_character_eq
feit_report_type Feit.E8CubicOriginalNormalizerPowerR51.original_weyl_inverse_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalNormalizerPowerR51.original_weyl_inverse_power
feit_report_type Feit.E8CubicOriginalNormalizerPowerR51.original_norm_normalizer_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalNormalizerPowerR51.original_norm_normalizer_covariance
feit_report_type Feit.E8CubicOriginalBQCancellationR51.original_bQ_one
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalBQCancellationR51.original_bQ_one

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E8CubicOriginalNormConjugacyR51,
    `Feit.E8CubicOriginalNormalizerPowerR51,
    `Feit.E8CubicOriginalBQCancellationR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
