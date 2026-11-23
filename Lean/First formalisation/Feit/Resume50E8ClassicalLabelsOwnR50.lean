import Feit.AxiomGate
import Feit.E8InvertedSplitClassicalLabelsR50

/-! New-only label reuse and normalized D5/A3 census audit. The original
Weyl/HC classification is separate. Exact aliases reuse stored native
constants, not reconstructed partition proofs. The direct-conclusion
guards are limited syntactic controls; printed reports may elide. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8InvertedSplitClassicalLabelsR50.partition_zero_card,
    `Feit.E8InvertedSplitClassicalLabelsR50.partition_1_card,
    `Feit.E8InvertedSplitClassicalLabelsR50.partition_2_card,
    `Feit.E8InvertedSplitClassicalLabelsR50.partition_4_card,
    `Feit.E8InvertedSplitClassicalLabelsR50.partition_5_card,
    `Feit.E8InvertedSplitClassicalLabelsR50.weight_normalization,
    `Feit.E8InvertedSplitClassicalLabelsR50.D5Labels,
    `Feit.E8InvertedSplitClassicalLabelsR50.A3Labels,
    `Feit.E8InvertedSplitClassicalLabelsR50.d5_labels_card,
    `Feit.E8InvertedSplitClassicalLabelsR50.a3_labels_card,
    `Feit.E8InvertedSplitClassicalLabelsR50.d5_a3_labels_card] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedSplitClassicalLabelsR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedSplitClassicalLabelsR50.weight_normalization
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedSplitClassicalLabelsR50.d5_labels_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedSplitClassicalLabelsR50.a3_labels_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedSplitClassicalLabelsR50.d5_a3_labels_card
feit_report_type Feit.E8InvertedSplitClassicalLabelsR50.weight_normalization
feit_report_type Feit.E8InvertedSplitClassicalLabelsR50.d5_labels_card
feit_report_type Feit.E8InvertedSplitClassicalLabelsR50.a3_labels_card
feit_report_type Feit.E8InvertedSplitClassicalLabelsR50.d5_a3_labels_card
#print Feit.E8InvertedSplitClassicalLabelsR50.D5Labels
#print Feit.E8InvertedSplitClassicalLabelsR50.A3Labels

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8InvertedSplitClassicalLabelsR50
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
