import Feit.AxiomGate
import Feit.E8SplitPrimeCuspidalTypesR48
import Feit.E8SplitPrimeProperSupportR48

/-! Only the two new E8 split-prime finite-deduction modules: thirteen selected
serialized values, two inductive type checks, two module gates/inventories,
eight limited direct-premise controls and three qualified type reports.
The raw source allocation and actual root-datum application are not inhabited
by these checks. Printed reports may elide large types at the bounded limit;
serialized expressions and axiom gates remain exact. No old proof replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E8SplitPrimeCuspidalTypesR48.componentRank,
    `Feit.E8SplitPrimeCuspidalTypesR48.rootCount,
    `Feit.E8SplitPrimeCuspidalTypesR48.semisimpleRank,
    `Feit.E8SplitPrimeCuspidalTypesR48.CuspidalComponent,
    `Feit.E8SplitPrimeCuspidalTypesR48.nonidentityComponents,
    `Feit.E8SplitPrimeCuspidalTypesR48.nonidentity_list_not_cuspidal,
    `Feit.E8SplitPrimeCuspidalTypesR48.original_non_cuspidal,
    `Feit.E8SplitPrimeCuspidalTypesR48.cuspidal_component_rank_ge_four,
    `Feit.E8SplitPrimeCuspidalTypesR48.proper_cuspidal_components,
    `Feit.E8SplitPrimeCuspidalTypesR48.equal_rank_ambient_component,
    `Feit.E8SplitPrimeProperSupportR48.singleton_cuspidal_support,
    `Feit.E8SplitPrimeProperSupportR48.original_proper_support_components,
    `Feit.E8SplitPrimeProperSupportR48.original_root_sets_equal] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
  for declaration in #[`Feit.E8SplitPrimeCuspidalTypesR48.Component,
      `Feit.E8SplitPrimeCuspidalTypesR48.NonidentityNode] do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected inductive type contains a placeholder: {declaration}"
    logInfo m!"FEIT_SELECTED_TYPE_CLEAN {declaration}"

feit_assert_module_axioms Feit.E8SplitPrimeCuspidalTypesR48
feit_assert_module_axioms Feit.E8SplitPrimeProperSupportR48
feit_assert_no_direct_conclusion_hypothesis Feit.E8SplitPrimeCuspidalTypesR48.nonidentity_list_not_cuspidal
feit_assert_no_direct_conclusion_hypothesis Feit.E8SplitPrimeCuspidalTypesR48.original_non_cuspidal
feit_assert_no_direct_conclusion_hypothesis Feit.E8SplitPrimeCuspidalTypesR48.cuspidal_component_rank_ge_four
feit_assert_no_direct_conclusion_hypothesis Feit.E8SplitPrimeCuspidalTypesR48.proper_cuspidal_components
feit_assert_no_direct_conclusion_hypothesis Feit.E8SplitPrimeCuspidalTypesR48.equal_rank_ambient_component
feit_assert_no_direct_conclusion_hypothesis Feit.E8SplitPrimeProperSupportR48.singleton_cuspidal_support
feit_assert_no_direct_conclusion_hypothesis Feit.E8SplitPrimeProperSupportR48.original_proper_support_components
feit_assert_no_direct_conclusion_hypothesis Feit.E8SplitPrimeProperSupportR48.original_root_sets_equal
feit_report_type Feit.E8SplitPrimeCuspidalTypesR48.original_non_cuspidal
feit_report_type Feit.E8SplitPrimeProperSupportR48.original_proper_support_components
feit_report_type Feit.E8SplitPrimeProperSupportR48.original_root_sets_equal

#print Feit.E8SplitPrimeCuspidalTypesR48.nonidentityComponents
#print Feit.E8SplitPrimeCuspidalTypesR48.CuspidalComponent

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8SplitPrimeCuspidalTypesR48,
      `Feit.E8SplitPrimeProperSupportR48] do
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
