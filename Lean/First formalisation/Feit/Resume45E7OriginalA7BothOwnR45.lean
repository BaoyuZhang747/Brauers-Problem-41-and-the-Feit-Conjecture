import Feit.AxiomGate
import Feit.E7A7OriginalBothMatchedR45
import Feit.E7DiagonalPairSmoothOrderR45

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Four NEW modules only. Ten selected serialized values, nine limited
direct-conclusion diagnostics, three qualified type reports and four module
inventories. The six R44 sign modules were audited separately and are not
audited again here. Raw-input packaging earns no independent proof credit. -/
run_cmd do
  for declaration in #[
    `Feit.E7DiagonalPairSmoothOrderR45.original_matched,
    `Feit.E7A7OriginalTwoFormsR45.FormSource.signed,
    `Feit.E7A7OriginalTwoFormsR45.original_forms_disjoint,
    `Feit.E7A7OriginalTwoFormsR45.original_union_card,
    `Feit.E7A7OriginalTwoFormsR45.original_central_partition,
    `Feit.E7A7OriginalFamilyInputsR45.FamilySource.all,
    `Feit.E7A7OriginalBothMatchedR45.SignedSource.signSource,
    `Feit.E7A7OriginalBothMatchedR45.SignedSource.matched,
    `Feit.E7A7OriginalBothMatchedR45.original_all88,
    `Feit.E7A7OriginalBothMatchedR45.original_44_central_types] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7DiagonalPairSmoothOrderR45
feit_assert_module_axioms Feit.E7A7OriginalTwoFormsR45
feit_assert_module_axioms Feit.E7A7OriginalFamilyInputsR45
feit_assert_module_axioms Feit.E7A7OriginalBothMatchedR45
feit_assert_no_direct_conclusion_hypothesis Feit.E7DiagonalPairSmoothOrderR45.original_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalTwoFormsR45.FormSource.signed
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalTwoFormsR45.original_forms_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalTwoFormsR45.original_union_card
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalTwoFormsR45.original_central_partition
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalFamilyInputsR45.FamilySource.all
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalBothMatchedR45.SignedSource.matched
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalBothMatchedR45.original_all88
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalBothMatchedR45.original_44_central_types
feit_report_type Feit.E7DiagonalPairSmoothOrderR45.original_matched
feit_report_type Feit.E7A7OriginalBothMatchedR45.original_all88
feit_report_type Feit.E7A7OriginalBothMatchedR45.original_44_central_types

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7DiagonalPairSmoothOrderR45,
    `Feit.E7A7OriginalTwoFormsR45, `Feit.E7A7OriginalFamilyInputsR45,
    `Feit.E7A7OriginalBothMatchedR45] do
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

