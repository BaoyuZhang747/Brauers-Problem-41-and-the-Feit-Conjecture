import Feit.AxiomGate
import Feit.E8OriginalCentralTwistR49
import Feit.E8OriginalCentralizerSupportR49
import Feit.E8NonToralOriginalHCSourceR49

/-! Only the new original central-twist and centralizer-support deductions plus
non-toral HC consumer: sixteen selected serialized values, two source/constructor type
checks, three module gates/inventories, seven limited direct-premise controls,
five qualified bounded type reports and two source definition/body reports.
The original central labels, normalizer/Levi quotient and Coxeter dictionary
remain precise published inputs. These checks do not inhabit those inputs,
prove the toral branch or claim whole split-prime. Printed reports can elide
large expressions; serialized placeholder checks remain exact. No old replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E8OriginalCentralTwistR49.stabilizer,
    `Feit.E8OriginalCentralTwistR49.original_parameter_fixed,
    `Feit.E8OriginalCentralTwistR49.original_stabilizer_le,
    `Feit.E8OriginalCentralTwistR49.original_field_invariant,
    `Feit.E8OriginalCentralTwistR49.original_field_invariant_of_parameter_power,
    `Feit.E8OriginalCentralTwistR49.relativeWeyl,
    `Feit.E8OriginalCentralTwistR49.original_relativeWeyl_le,
    `Feit.E8OriginalCentralTwistR49.originalRelativeEmbedding,
    `Feit.E8OriginalCentralTwistR49.originalRelativeEmbedding_injective,
    `Feit.E8OriginalCentralTwistR49.originalRelativeEmbedding_val,
    `Feit.E8OriginalCentralTwistR49.nativeRelativeEmbedding,
    `Feit.E8OriginalCentralTwistR49.nativeRelativeEmbedding_injective,
    `Feit.E8OriginalCentralTwistR49.nativeRelativeEmbedding_val,
    `Feit.E8OriginalCentralizerSupportR49.rootGenerated,
    `Feit.E8OriginalCentralizerSupportR49.original_support_is_central,
    `Feit.E8NonToralOriginalHCSourceR49.original_nontoral_hc_full_actor] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
  for declaration in #[`Feit.E8OriginalCentralTwistR49.Source,
      `Feit.E8OriginalCentralTwistR49.Source.mk] do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source type contains a placeholder: {declaration}"
    logInfo m!"FEIT_SELECTED_TYPE_CLEAN {declaration}"

feit_assert_module_axioms Feit.E8OriginalCentralTwistR49
feit_assert_module_axioms Feit.E8OriginalCentralizerSupportR49
feit_assert_module_axioms Feit.E8NonToralOriginalHCSourceR49
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalCentralTwistR49.original_parameter_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalCentralTwistR49.original_stabilizer_le
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalCentralTwistR49.original_field_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalCentralTwistR49.original_field_invariant_of_parameter_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalCentralTwistR49.original_relativeWeyl_le
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonToralOriginalHCSourceR49.original_nontoral_hc_full_actor
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalCentralizerSupportR49.original_support_is_central
feit_report_type Feit.E8OriginalCentralTwistR49.original_stabilizer_le
feit_report_type Feit.E8OriginalCentralTwistR49.original_field_invariant_of_parameter_power
feit_report_type Feit.E8OriginalCentralTwistR49.nativeRelativeEmbedding_injective
feit_report_type Feit.E8NonToralOriginalHCSourceR49.original_nontoral_hc_full_actor
feit_report_type Feit.E8OriginalCentralizerSupportR49.original_support_is_central
#print Feit.E8OriginalCentralTwistR49.Source
#print Feit.E8OriginalCentralizerSupportR49.rootGenerated

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8OriginalCentralTwistR49,
      `Feit.E8OriginalCentralizerSupportR49,
      `Feit.E8NonToralOriginalHCSourceR49] do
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
