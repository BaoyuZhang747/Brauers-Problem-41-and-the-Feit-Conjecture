import Feit.AxiomGate
import Feit.E6UnipotentTwistedLowerMatchedR46
import Feit.E6UnipotentTwistedOriginalActorR46
import Feit.E6UnipotentTwistedOriginalDataR46
import Feit.E6UnipotentTwistedHCOriginalR46
import Feit.E6UnipotentSelectedSeedsR46
import Feit.E6UnipotentSplitLowerMatchedR46
import Feit.E6UnipotentSplitProductUpperR46
import Feit.E6UnipotentTwistedThirtyR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Eight NEW unipotent composition modules only: eleven selected serialized
proofs, eleven limited direct-premise controls, eight module gates and full
inventories. The four reports expose the terminal raw HC and intermediate
split product interfaces. Input records and forwarding have zero independent
mathematical credit. These checks do not certify source applicability or
complete the original thirty-plus-thirty union. No old audit is replayed. -/
run_cmd do
  for declaration in #[`Feit.E6UnipotentTwistedLowerMatchedR46.from_same_upper,
      `Feit.E6UnipotentTwistedOriginalActorR46.from_constructed_upper,
      `Feit.E6UnipotentTwistedOriginalDataR46.OriginalData.finish,
      `Feit.E6UnipotentTwistedHCOriginalR46.original_nontoral_matched,
      `Feit.E6UnipotentTwistedHCOriginalR46.original_toral_matched,
      `Feit.E6UnipotentSelectedSeedsR46.exists_split_twisted_seeds,
      `Feit.E6UnipotentSplitLowerMatchedR46.from_same_upper,
      `Feit.E6UnipotentSplitProductUpperR46.from_constructed_field_upper,
      `Feit.E6UnipotentTwistedThirtyR46.RawCase.matched,
      `Feit.E6UnipotentTwistedThirtyR46.label_card,
      `Feit.E6UnipotentTwistedThirtyR46.original_twisted_thirty] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6UnipotentTwistedLowerMatchedR46
feit_assert_module_axioms Feit.E6UnipotentTwistedOriginalActorR46
feit_assert_module_axioms Feit.E6UnipotentTwistedOriginalDataR46
feit_assert_module_axioms Feit.E6UnipotentTwistedHCOriginalR46
feit_assert_module_axioms Feit.E6UnipotentSelectedSeedsR46
feit_assert_module_axioms Feit.E6UnipotentSplitLowerMatchedR46
feit_assert_module_axioms Feit.E6UnipotentSplitProductUpperR46
feit_assert_module_axioms Feit.E6UnipotentTwistedThirtyR46
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentTwistedLowerMatchedR46.from_same_upper
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentTwistedOriginalActorR46.from_constructed_upper
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentTwistedOriginalDataR46.OriginalData.finish
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentTwistedHCOriginalR46.original_nontoral_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentTwistedHCOriginalR46.original_toral_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentSelectedSeedsR46.exists_split_twisted_seeds
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentSplitLowerMatchedR46.from_same_upper
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentSplitProductUpperR46.from_constructed_field_upper
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentTwistedThirtyR46.RawCase.matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentTwistedThirtyR46.label_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentTwistedThirtyR46.original_twisted_thirty
feit_report_type Feit.E6UnipotentTwistedHCOriginalR46.original_nontoral_matched
feit_report_type Feit.E6UnipotentTwistedHCOriginalR46.original_toral_matched
feit_report_type Feit.E6UnipotentSplitProductUpperR46.from_constructed_field_upper
feit_report_type Feit.E6UnipotentTwistedThirtyR46.original_twisted_thirty

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6UnipotentTwistedLowerMatchedR46, `Feit.E6UnipotentTwistedOriginalActorR46, `Feit.E6UnipotentTwistedOriginalDataR46, `Feit.E6UnipotentTwistedHCOriginalR46, `Feit.E6UnipotentSelectedSeedsR46, `Feit.E6UnipotentSplitLowerMatchedR46, `Feit.E6UnipotentSplitProductUpperR46, `Feit.E6UnipotentTwistedThirtyR46] do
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
