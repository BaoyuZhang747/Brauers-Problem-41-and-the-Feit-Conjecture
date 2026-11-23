import Feit.AxiomGate
import Feit.CommonVirtualOriginalIntersectionR48
import Feit.EvenDOriginalVirtualLeviR48
import Feit.EvenDOriginalFullGeometricMatchedR48
import Feit.EvenDOriginalA2UnitLeviR48
import Feit.EvenDOriginalA2MiddleLeviR48
import Feit.EvenDOriginalA2AllLabelsLeviR48
import Feit.EvenDOriginalFullGeometricLeviR48
import Feit.EvenDOriginalCommonLeviR48
import Feit.EvenDOriginalTwoGeometricLeviR48

/-! Focused new-only original full-actor and exact-Levi return audit.
Primitive source applicability and rational-Levi identification are separate.
Direct controls are limited; printed elisions remain explicitly qualified.
No earlier module audit or proof is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.CommonVirtualOriginalIntersectionR48.exists_original_intersection,
    `Feit.EvenDOriginalVirtualLeviR48.exists_original_Levi_matched,
    `Feit.EvenDOriginalFullGeometricMatchedR48.original_full_geometric_matched,
    `Feit.EvenDOriginalFullGeometricMatchedR48.original_A1_cubed_full_stabilizer,
    `Feit.EvenDOriginalA2UnitLeviR48.original_unit_full_stabilizer_Levi,
    `Feit.EvenDOriginalA2MiddleLeviR48.original_middle_full_stabilizer_Levi,
    `Feit.EvenDOriginalA2AllLabelsLeviR48.original_all_three_labels_full_stabilizer_Levi,
    `Feit.EvenDOriginalFullGeometricLeviR48.original_full_geometric_Levi,
    `Feit.EvenDOriginalFullGeometricLeviR48.original_A1_cubed_Levi_full_stabilizer,
    `Feit.EvenDOriginalCommonLeviR48.original_two_branch_Levi_full_stabilizer,
    `Feit.EvenDOriginalTwoGeometricLeviR48.original_two_geometric_sources_Levi_full_stabilizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.CommonVirtualOriginalIntersectionR48
feit_assert_module_axioms Feit.EvenDOriginalVirtualLeviR48
feit_assert_module_axioms Feit.EvenDOriginalFullGeometricMatchedR48
feit_assert_module_axioms Feit.EvenDOriginalA2UnitLeviR48
feit_assert_module_axioms Feit.EvenDOriginalA2MiddleLeviR48
feit_assert_module_axioms Feit.EvenDOriginalA2AllLabelsLeviR48
feit_assert_module_axioms Feit.EvenDOriginalFullGeometricLeviR48
feit_assert_no_direct_conclusion_hypothesis Feit.CommonVirtualOriginalIntersectionR48.exists_original_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalVirtualLeviR48.exists_original_Levi_matched
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFullGeometricMatchedR48.original_full_geometric_matched
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFullGeometricMatchedR48.original_A1_cubed_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2UnitLeviR48.original_unit_full_stabilizer_Levi
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2MiddleLeviR48.original_middle_full_stabilizer_Levi
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2AllLabelsLeviR48.original_all_three_labels_full_stabilizer_Levi
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFullGeometricLeviR48.original_full_geometric_Levi
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFullGeometricLeviR48.original_A1_cubed_Levi_full_stabilizer
feit_report_type Feit.CommonVirtualOriginalIntersectionR48.exists_original_intersection
feit_report_type Feit.EvenDOriginalVirtualLeviR48.exists_original_Levi_matched
feit_report_type Feit.EvenDOriginalA2AllLabelsLeviR48.original_all_three_labels_full_stabilizer_Levi
feit_report_type Feit.EvenDOriginalFullGeometricLeviR48.original_full_geometric_Levi
feit_report_type Feit.EvenDOriginalFullGeometricLeviR48.original_A1_cubed_Levi_full_stabilizer

feit_assert_module_axioms Feit.EvenDOriginalCommonLeviR48
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonLeviR48.original_two_branch_Levi_full_stabilizer
feit_report_type Feit.EvenDOriginalCommonLeviR48.original_two_branch_Levi_full_stabilizer
feit_assert_module_axioms Feit.EvenDOriginalTwoGeometricLeviR48
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalTwoGeometricLeviR48.original_two_geometric_sources_Levi_full_stabilizer
feit_report_type Feit.EvenDOriginalTwoGeometricLeviR48.original_two_geometric_sources_Levi_full_stabilizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.CommonVirtualOriginalIntersectionR48,
    `Feit.EvenDOriginalVirtualLeviR48,
    `Feit.EvenDOriginalFullGeometricMatchedR48,
    `Feit.EvenDOriginalA2UnitLeviR48,
    `Feit.EvenDOriginalA2MiddleLeviR48,
    `Feit.EvenDOriginalA2AllLabelsLeviR48,
    `Feit.EvenDOriginalFullGeometricLeviR48,
    `Feit.EvenDOriginalCommonLeviR48,
    `Feit.EvenDOriginalTwoGeometricLeviR48] do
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
