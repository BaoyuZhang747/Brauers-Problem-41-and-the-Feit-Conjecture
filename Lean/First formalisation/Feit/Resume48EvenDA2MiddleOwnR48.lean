import Feit.AxiomGate
import Feit.EvenDOriginalPreimageSourceR48
import Feit.EvenDOriginalA2ProjectedFourR48
import Feit.EvenDOriginalA2MiddleVirtualR48
import Feit.EvenDOriginalA2MiddleMatchedR48
import Feit.EvenDOriginalA2AllLabelsMatchedR48

/-! Focused new-only serialized audit. Raw geometric/source applicability
is checked independently and is not certified by these syntactic controls.
Intermediate Branch records contain constructed outputs; original callers
must construct those outputs internally. Printed elisions remain qualified. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalPreimageSourceR48.Source.exists_virtual,
    `Feit.EvenDOriginalA2ProjectedFourR48.exists_original_projected_four,
    `Feit.EvenDOriginalA2MiddleVirtualR48.exists_original_middle_virtual,
    `Feit.EvenDOriginalA2MiddleMatchedR48.original_middle_full_stabilizer_matched,
    `Feit.EvenDOriginalA2AllLabelsMatchedR48.original_all_three_labels_full_stabilizer_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[`Feit.EvenDOriginalPreimageSourceR48.Source,
      `Feit.EvenDOriginalPreimageSourceR48.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_INPUT_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected input type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalPreimageSourceR48
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalPreimageSourceR48.Source.exists_virtual
feit_report_type Feit.EvenDOriginalPreimageSourceR48.Source.mk
feit_assert_module_axioms Feit.EvenDOriginalA2ProjectedFourR48
feit_assert_module_axioms Feit.EvenDOriginalA2MiddleVirtualR48
feit_assert_module_axioms Feit.EvenDOriginalA2MiddleMatchedR48
feit_assert_module_axioms Feit.EvenDOriginalA2AllLabelsMatchedR48
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2AllLabelsMatchedR48.original_all_three_labels_full_stabilizer_matched
feit_report_type Feit.EvenDOriginalA2AllLabelsMatchedR48.original_all_three_labels_full_stabilizer_matched
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2ProjectedFourR48.exists_original_projected_four
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2MiddleVirtualR48.exists_original_middle_virtual
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2MiddleMatchedR48.original_middle_full_stabilizer_matched
feit_report_type Feit.EvenDOriginalA2ProjectedFourR48.exists_original_projected_four
feit_report_type Feit.EvenDOriginalA2MiddleVirtualR48.exists_original_middle_virtual
feit_report_type Feit.EvenDOriginalA2MiddleMatchedR48.original_middle_full_stabilizer_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalPreimageSourceR48, `Feit.EvenDOriginalA2ProjectedFourR48, `Feit.EvenDOriginalA2MiddleVirtualR48, `Feit.EvenDOriginalA2MiddleMatchedR48, `Feit.EvenDOriginalA2AllLabelsMatchedR48] do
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
