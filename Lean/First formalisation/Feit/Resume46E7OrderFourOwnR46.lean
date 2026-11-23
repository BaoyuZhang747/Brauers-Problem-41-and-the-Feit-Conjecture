import Feit.AxiomGate
import Feit.E7OrderFourOriginalLabelsR46
import Feit.E7OrderFourOriginalCensusR46
import Feit.E7OrderFourOriginalSingleRestrictionsR46
import Feit.E7OrderFourOriginalPairedR46
import Feit.E7OrderFourOriginalAllSingleR46
import Feit.E7OrderFourOriginalSingleSeriesJoinR46
import Feit.E7OrderFourOriginalAllSixtyR46
import Feit.E7OrderFourOriginalQuotientConclusionR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Eight new original order-four modules only: literal A3-squared A1
partition packets, the split40/twisted20 census and original matched
conclusions. Ten selected serialized checks, eight limited direct-premise
controls, three qualified type reports and eight inventories. No earlier
D4/A7 audit is replayed. These syntactic checks do not certify the original
quotient, Jordan, uniform-pairing or selected-inverter source applicability;
those conditions remain explicit in the checked statements. -/

run_cmd do
  for declaration in #[`Feit.E7OrderFourOriginalLabelsR46.representative_orbit_iff,
      `Feit.E7OrderFourOriginalCensusR46.original_split_partition,
      `Feit.E7OrderFourOriginalCensusR46.original_census60,
      `Feit.E7OrderFourOriginalSingleRestrictionsR46.original_inflated20,
      `Feit.E7OrderFourOriginalPairedR46.original_split_paired20,
      `Feit.E7OrderFourOriginalPairedR46.original_twisted_paired20,
      `Feit.E7OrderFourOriginalAllSingleR46.original_all20,
      `Feit.E7OrderFourOriginalSingleSeriesJoinR46.original_adjoint_single_series,
      `Feit.E7OrderFourOriginalAllSixtyR46.original_all60,
      `Feit.E7OrderFourOriginalQuotientConclusionR46.original_all60_from_quotient] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderFourOriginalLabelsR46
feit_assert_module_axioms Feit.E7OrderFourOriginalCensusR46
feit_assert_module_axioms Feit.E7OrderFourOriginalSingleRestrictionsR46
feit_assert_module_axioms Feit.E7OrderFourOriginalPairedR46
feit_assert_module_axioms Feit.E7OrderFourOriginalAllSingleR46
feit_assert_module_axioms Feit.E7OrderFourOriginalSingleSeriesJoinR46
feit_assert_module_axioms Feit.E7OrderFourOriginalAllSixtyR46
feit_assert_module_axioms Feit.E7OrderFourOriginalQuotientConclusionR46

feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalLabelsR46.representative_orbit_iff
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalCensusR46.original_census60
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalSingleRestrictionsR46.original_inflated20
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalPairedR46.original_split_paired20
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalAllSingleR46.original_all20
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalSingleSeriesJoinR46.original_adjoint_single_series
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalAllSixtyR46.original_all60
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalQuotientConclusionR46.original_all60_from_quotient

feit_report_type Feit.E7OrderFourOriginalCensusR46.original_census60
feit_report_type Feit.E7OrderFourOriginalAllSingleR46.original_all20
feit_report_type Feit.E7OrderFourOriginalQuotientConclusionR46.original_all60_from_quotient

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderFourOriginalLabelsR46,
      `Feit.E7OrderFourOriginalCensusR46,
      `Feit.E7OrderFourOriginalSingleRestrictionsR46,
      `Feit.E7OrderFourOriginalPairedR46,
      `Feit.E7OrderFourOriginalAllSingleR46,
      `Feit.E7OrderFourOriginalSingleSeriesJoinR46,
      `Feit.E7OrderFourOriginalAllSixtyR46,
      `Feit.E7OrderFourOriginalQuotientConclusionR46] do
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
