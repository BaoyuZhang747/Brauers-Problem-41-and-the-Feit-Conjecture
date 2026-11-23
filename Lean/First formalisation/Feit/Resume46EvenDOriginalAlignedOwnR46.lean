import Feit.AxiomGate
import Feit.EvenDOriginalFullSupplementR46
import Feit.EvenDOriginalAlignedCommonVirtualR46
import Feit.EvenDOriginalAlignedCommonMatchedR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Three new original common-fibre assembly modules only. Five serialized
expression/axiom checks and five proposition controls, three module gates and
qualified type reports. Source applicability and original branch embeddings
remain separate. No prior successful audit is replayed; printed deep terms
may be elided. -/

run_cmd do
  for declaration in #[`Feit.EvenDOriginalFullSupplementR46.original_full_image, `Feit.EvenDOriginalFullSupplementR46.original_full_supplement, `Feit.EvenDOriginalFullSupplementR46.original_common_fibre_indices, `Feit.EvenDOriginalAlignedCommonVirtualR46.original_aligned_virtual, `Feit.EvenDOriginalAlignedCommonMatchedR46.original_aligned_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalFullSupplementR46
feit_assert_module_axioms Feit.EvenDOriginalAlignedCommonVirtualR46
feit_assert_module_axioms Feit.EvenDOriginalAlignedCommonMatchedR46
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFullSupplementR46.original_full_image
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFullSupplementR46.original_full_supplement
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFullSupplementR46.original_common_fibre_indices
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalAlignedCommonVirtualR46.original_aligned_virtual
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalAlignedCommonMatchedR46.original_aligned_matched
feit_report_type Feit.EvenDOriginalFullSupplementR46.original_common_fibre_indices
feit_report_type Feit.EvenDOriginalAlignedCommonVirtualR46.original_aligned_virtual
feit_report_type Feit.EvenDOriginalAlignedCommonMatchedR46.original_aligned_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalFullSupplementR46, `Feit.EvenDOriginalAlignedCommonVirtualR46, `Feit.EvenDOriginalAlignedCommonMatchedR46] do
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
