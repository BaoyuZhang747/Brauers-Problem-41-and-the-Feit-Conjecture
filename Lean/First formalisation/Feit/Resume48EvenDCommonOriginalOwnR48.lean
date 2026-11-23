import Feit.AxiomGate
import Feit.EvenDOriginalCommonLowerR46
import Feit.EvenDOriginalCommonSeriesR46
import Feit.EvenDOriginalCommonBranchR46
import Feit.EvenDOriginalCommonOrdinaryR47
import Feit.EvenDOriginalCommonMatchedR47
import Feit.EvenDOriginalBranchFromNormalR47
import Feit.EvenDOriginalQuotientBranchR47
import Feit.EvenDOriginalFullStabilizerReturnR48
import Feit.EvenDOriginalQuotientSourceR48
import Feit.EvenDOriginalTwoGeometricMatchedR48
import Feit.EvenDOriginalSingleGeometricMatchedR48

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
    `Feit.EvenDOriginalCommonLowerR46.lowerPoint,
    `Feit.EvenDOriginalCommonLowerR46.lowerPoint_bijective,
    `Feit.EvenDOriginalCommonLowerR46.lowerEquiv,
    `Feit.EvenDOriginalCommonLowerR46.lowerEquiv_val,
    `Feit.EvenDOriginalCommonLowerR46.original_common_proper,
    `Feit.EvenDOriginalCommonLowerR46.original_branch_contains_normal,
    `Feit.EvenDOriginalCommonLowerR46.original_lower_coordinates,
    `Feit.EvenDOriginalCommonLowerR46.original_lower_transport,
    `Feit.EvenDOriginalCommonSeriesR46.operator,
    `Feit.EvenDOriginalCommonSeriesR46.series,
    `Feit.EvenDOriginalCommonSeriesR46.signed_in_coordinates,
    `Feit.EvenDOriginalCommonSeriesR46.original_branch_source,
    `Feit.EvenDOriginalCommonBranchR46.lower,
    `Feit.EvenDOriginalCommonBranchR46.lower_le,
    `Feit.EvenDOriginalCommonBranchR46.contains_normal,
    `Feit.EvenDOriginalCommonBranchR46.theta,
    `Feit.EvenDOriginalCommonBranchR46.source,
    `Feit.EvenDOriginalCommonBranchR46.exists_virtual,
    `Feit.EvenDOriginalCommonBranchR46.full_centralizer_trivial,
    `Feit.EvenDOriginalCommonOrdinaryR47.lowerAction,
    `Feit.EvenDOriginalCommonOrdinaryR47.domain_transport,
    `Feit.EvenDOriginalCommonOrdinaryR47.closure_transport,
    `Feit.EvenDOriginalCommonOrdinaryR47.unique_in_coordinates,
    `Feit.EvenDOriginalCommonOrdinaryR47.stability_in_coordinates,
    `Feit.EvenDOriginalCommonOrdinaryR47.covariance_in_coordinates,
    `Feit.EvenDOriginalCommonOrdinaryR47.galois_in_coordinates,
    `Feit.EvenDOriginalCommonMatchedR47.original_two_branch_matched,
    `Feit.EvenDOriginalBranchFromNormalR47.originalOperator,
    `Feit.EvenDOriginalBranchFromNormalR47.originalSeries,
    `Feit.EvenDOriginalBranchFromNormalR47.branch_from_original_normal_output,
    `Feit.EvenDOriginalQuotientBranchR47.original_toral_A1_branch,
    `Feit.EvenDOriginalFullStabilizerReturnR48.original_full_action_image,
    `Feit.EvenDOriginalFullStabilizerReturnR48.original_two_branch_full_stabilizer,
    `Feit.EvenDOriginalQuotientSourceR48.Source.lower,
    `Feit.EvenDOriginalQuotientSourceR48.Source.exists_branch,
    `Feit.EvenDOriginalTwoGeometricMatchedR48.original_two_geometric_sources_full_stabilizer,
    `Feit.EvenDOriginalSingleGeometricMatchedR48.original_single_geometric_full_stabilizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[`Feit.EvenDOriginalCommonBranchR46.Branch, `Feit.EvenDOriginalCommonBranchR46.Branch.mk, `Feit.EvenDOriginalQuotientSourceR48.Source, `Feit.EvenDOriginalQuotientSourceR48.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_INPUT_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected input type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalCommonLowerR46
feit_assert_module_axioms Feit.EvenDOriginalCommonSeriesR46
feit_assert_module_axioms Feit.EvenDOriginalCommonBranchR46
feit_assert_module_axioms Feit.EvenDOriginalCommonOrdinaryR47
feit_assert_module_axioms Feit.EvenDOriginalCommonMatchedR47
feit_assert_module_axioms Feit.EvenDOriginalBranchFromNormalR47
feit_assert_module_axioms Feit.EvenDOriginalQuotientBranchR47
feit_assert_module_axioms Feit.EvenDOriginalFullStabilizerReturnR48
feit_assert_module_axioms Feit.EvenDOriginalQuotientSourceR48
feit_assert_module_axioms Feit.EvenDOriginalTwoGeometricMatchedR48
feit_assert_module_axioms Feit.EvenDOriginalSingleGeometricMatchedR48
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonLowerR46.original_lower_transport
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonSeriesR46.original_branch_source
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonBranchR46.exists_virtual
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonOrdinaryR47.unique_in_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonMatchedR47.original_two_branch_matched
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalBranchFromNormalR47.branch_from_original_normal_output
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalQuotientBranchR47.original_toral_A1_branch
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFullStabilizerReturnR48.original_full_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFullStabilizerReturnR48.original_two_branch_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalQuotientSourceR48.Source.exists_branch
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalTwoGeometricMatchedR48.original_two_geometric_sources_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSingleGeometricMatchedR48.original_single_geometric_full_stabilizer
feit_report_type Feit.EvenDOriginalSingleGeometricMatchedR48.original_single_geometric_full_stabilizer
feit_report_type Feit.EvenDOriginalCommonBranchR46.Branch.mk
feit_report_type Feit.EvenDOriginalQuotientSourceR48.Source.mk
feit_report_type Feit.EvenDOriginalQuotientSourceR48.Source.exists_branch
feit_report_type Feit.EvenDOriginalTwoGeometricMatchedR48.original_two_geometric_sources_full_stabilizer
feit_report_type Feit.EvenDOriginalFullStabilizerReturnR48.original_two_branch_full_stabilizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalCommonLowerR46, `Feit.EvenDOriginalCommonSeriesR46, `Feit.EvenDOriginalCommonBranchR46, `Feit.EvenDOriginalCommonOrdinaryR47, `Feit.EvenDOriginalCommonMatchedR47, `Feit.EvenDOriginalBranchFromNormalR47, `Feit.EvenDOriginalQuotientBranchR47, `Feit.EvenDOriginalFullStabilizerReturnR48, `Feit.EvenDOriginalQuotientSourceR48, `Feit.EvenDOriginalTwoGeometricMatchedR48, `Feit.EvenDOriginalSingleGeometricMatchedR48] do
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
