import Feit.AxiomGate
import Feit.E7D4OriginalProjectionActionR50
import Feit.E7D4OriginalSourceConclusionR50
import Feit.E7D4OriginalFrobeniusCosetR51
import Feit.E7D4OriginalCosetConjugacyR51

/-! First new-only D4 original-source cohort audit: twelve theorem values,
one zero-extension definition, two source types, four complete module
gates/inventories, twelve limited direct-conclusion controls and fifteen
bounded type reports. The prior all98, census and R46 audits are reused.
Actual three-J compatibility, canonical normalized Frobenius-coset columns,
root maps and original field/component actors remain source applications.
This audit does not establish those separately reviewed obligations. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7D4OriginalProjectionActionR50.original_projection_reindex,
    `Feit.E7D4OriginalProjectionActionR50.original_selected_projection,
    `Feit.E7D4OriginalProjectionActionR50.original_field_projection,
    `Feit.E7D4OriginalProjectionActionR50.original_component_projection,
    `Feit.E7D4OriginalSourceConclusionR50.original_d4_from_original_sources,
    `Feit.E7D4OriginalFrobeniusCosetR51.zeroExtend,
    `Feit.E7D4OriginalFrobeniusCosetR51.original_coset_restriction,
    `Feit.E7D4OriginalFrobeniusCosetR51.original_projection_injective,
    `Feit.E7D4OriginalFrobeniusCosetR51.original_projection_eq,
    `Feit.E7D4OriginalFrobeniusCosetR51.original_projection_class,
    `Feit.E7D4OriginalFrobeniusCosetR51.original_columns_covariance,
    `Feit.E7D4OriginalCosetConjugacyR51.original_conjugation_reduction,
    `Feit.E7D4OriginalCosetConjugacyR51.original_full_coset_class] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
  for declaration in #[
    `Feit.E7D4OriginalProjectionActionR50.Source,
    `Feit.E7D4OriginalProjectionActionR50.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_STRUCTURAL_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7D4OriginalProjectionActionR50
feit_assert_module_axioms Feit.E7D4OriginalSourceConclusionR50
feit_assert_module_axioms Feit.E7D4OriginalFrobeniusCosetR51
feit_assert_module_axioms Feit.E7D4OriginalCosetConjugacyR51
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalProjectionActionR50.original_projection_reindex
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalProjectionActionR50.original_selected_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalProjectionActionR50.original_field_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalProjectionActionR50.original_component_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalSourceConclusionR50.original_d4_from_original_sources
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalFrobeniusCosetR51.original_coset_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalFrobeniusCosetR51.original_projection_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalFrobeniusCosetR51.original_projection_eq
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalFrobeniusCosetR51.original_projection_class
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalFrobeniusCosetR51.original_columns_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalCosetConjugacyR51.original_conjugation_reduction
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalCosetConjugacyR51.original_full_coset_class
feit_report_type Feit.E7D4OriginalProjectionActionR50.original_projection_reindex
feit_report_type Feit.E7D4OriginalProjectionActionR50.original_selected_projection
feit_report_type Feit.E7D4OriginalProjectionActionR50.original_field_projection
feit_report_type Feit.E7D4OriginalProjectionActionR50.original_component_projection
feit_report_type Feit.E7D4OriginalSourceConclusionR50.original_d4_from_original_sources
feit_report_type Feit.E7D4OriginalFrobeniusCosetR51.zeroExtend
feit_report_type Feit.E7D4OriginalFrobeniusCosetR51.original_coset_restriction
feit_report_type Feit.E7D4OriginalFrobeniusCosetR51.original_projection_injective
feit_report_type Feit.E7D4OriginalFrobeniusCosetR51.original_projection_eq
feit_report_type Feit.E7D4OriginalFrobeniusCosetR51.original_projection_class
feit_report_type Feit.E7D4OriginalFrobeniusCosetR51.original_columns_covariance
feit_report_type Feit.E7D4OriginalProjectionActionR50.Source
feit_report_type Feit.E7D4OriginalProjectionActionR50.Source.mk

feit_report_type Feit.E7D4OriginalCosetConjugacyR51.original_conjugation_reduction
feit_report_type Feit.E7D4OriginalCosetConjugacyR51.original_full_coset_class

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E7D4OriginalProjectionActionR50,
    `Feit.E7D4OriginalSourceConclusionR50,
    `Feit.E7D4OriginalFrobeniusCosetR51,
    `Feit.E7D4OriginalCosetConjugacyR51] do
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
