import Feit.AxiomGate
import Feit.E8RealOddOriginalUnipotentTransportR50
import Feit.E8RealOddOriginalInducedReturnsR50
import Feit.E8RealOddOriginalPairOrbitsR50
import Feit.E8RealOddOriginalTwistReturnsR50
import Feit.E8RealOddOriginalReturnComparisonR50
import Feit.E8RealOddOriginalConjugatorNormalizerR50

/-! First audit of the same-label and combined-return cohort only.
The earlier Lang/inertia and fixed-quotient audits are excluded. The
canonical rational-pair and original central-duality applications remain
separate from these native deductions. No old mathematical proof replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8RealOddOriginalUnipotentTransportR50.sameLabel,
      `Feit.E8RealOddOriginalUnipotentTransportR50.sameLabel_trace,
      `Feit.E8RealOddOriginalUnipotentTransportR50.original_coefficient_equivariant,
      `Feit.E8RealOddOriginalUnipotentTransportR50.original_reindex_equivariant,
      `Feit.E8RealOddOriginalUnipotentTransportR50.original_field_equivariant,
      `Feit.E8RealOddOriginalUnipotentTransportR50.original_matched_normalizer_equivariant,
      `Feit.E8RealOddOriginalInducedReturnsR50.original_induced_combined_return,
      `Feit.E8RealOddOriginalPairOrbitsR50.original_twisted_pair_eq,
      `Feit.E8RealOddOriginalPairOrbitsR50.original_pair_orbits,
      `Feit.E8RealOddOriginalTwistReturnsR50.sameLabel_closure_trace,
      `Feit.E8RealOddOriginalTwistReturnsR50.original_cyclotomic_equivariant,
      `Feit.E8RealOddOriginalTwistReturnsR50.original_lower_pair_return,
      `Feit.E8RealOddOriginalReturnComparisonR50.original_upper_pair_return,
      `Feit.E8RealOddOriginalReturnComparisonR50.original_combined_return,
      `Feit.E8RealOddOriginalConjugatorNormalizerR50.original_centralizer_of_same_zpowers,
      `Feit.E8RealOddOriginalConjugatorNormalizerR50.original_coprime_power_centralizer,
      `Feit.E8RealOddOriginalConjugatorNormalizerR50.original_inverse_conjugator_normalizes,
      `Feit.E8RealOddOriginalConjugatorNormalizerR50.original_rational_coprime_conjugator] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[
      `Feit.E8RealOddOriginalUnipotentTransportR50.Source,
      `Feit.E8RealOddOriginalUnipotentTransportR50.Source.mk,
      `Feit.E8RealOddOriginalPairOrbitsR50.CentralSeries,
      `Feit.E8RealOddOriginalPairOrbitsR50.CentralSeries.mk,
      `Feit.E8RealOddOriginalReturnComparisonR50.JordanSource,
      `Feit.E8RealOddOriginalReturnComparisonR50.JordanSource.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_SOURCE_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalUnipotentTransportR50
feit_assert_module_axioms Feit.E8RealOddOriginalInducedReturnsR50
feit_assert_module_axioms Feit.E8RealOddOriginalPairOrbitsR50
feit_assert_module_axioms Feit.E8RealOddOriginalTwistReturnsR50
feit_assert_module_axioms Feit.E8RealOddOriginalReturnComparisonR50
feit_assert_module_axioms Feit.E8RealOddOriginalConjugatorNormalizerR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalUnipotentTransportR50.sameLabel_trace
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalUnipotentTransportR50.original_coefficient_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalUnipotentTransportR50.original_reindex_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalUnipotentTransportR50.original_field_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalUnipotentTransportR50.original_matched_normalizer_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalInducedReturnsR50.original_induced_combined_return
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalPairOrbitsR50.original_twisted_pair_eq
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalPairOrbitsR50.original_pair_orbits
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalTwistReturnsR50.sameLabel_closure_trace
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalTwistReturnsR50.original_cyclotomic_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalTwistReturnsR50.original_lower_pair_return
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalReturnComparisonR50.original_upper_pair_return
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalReturnComparisonR50.original_combined_return
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalConjugatorNormalizerR50.original_centralizer_of_same_zpowers
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalConjugatorNormalizerR50.original_coprime_power_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalConjugatorNormalizerR50.original_inverse_conjugator_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalConjugatorNormalizerR50.original_rational_coprime_conjugator
feit_report_type Feit.E8RealOddOriginalUnipotentTransportR50.sameLabel
feit_report_type Feit.E8RealOddOriginalUnipotentTransportR50.sameLabel_trace
feit_report_type Feit.E8RealOddOriginalUnipotentTransportR50.original_coefficient_equivariant
feit_report_type Feit.E8RealOddOriginalUnipotentTransportR50.original_reindex_equivariant
feit_report_type Feit.E8RealOddOriginalUnipotentTransportR50.original_field_equivariant
feit_report_type Feit.E8RealOddOriginalUnipotentTransportR50.original_matched_normalizer_equivariant
feit_report_type Feit.E8RealOddOriginalInducedReturnsR50.original_induced_combined_return
feit_report_type Feit.E8RealOddOriginalPairOrbitsR50.original_twisted_pair_eq
feit_report_type Feit.E8RealOddOriginalPairOrbitsR50.original_pair_orbits
feit_report_type Feit.E8RealOddOriginalTwistReturnsR50.sameLabel_closure_trace
feit_report_type Feit.E8RealOddOriginalTwistReturnsR50.original_cyclotomic_equivariant
feit_report_type Feit.E8RealOddOriginalTwistReturnsR50.original_lower_pair_return
feit_report_type Feit.E8RealOddOriginalReturnComparisonR50.original_upper_pair_return
feit_report_type Feit.E8RealOddOriginalReturnComparisonR50.original_combined_return
feit_report_type Feit.E8RealOddOriginalConjugatorNormalizerR50.original_centralizer_of_same_zpowers
feit_report_type Feit.E8RealOddOriginalConjugatorNormalizerR50.original_coprime_power_centralizer
feit_report_type Feit.E8RealOddOriginalConjugatorNormalizerR50.original_inverse_conjugator_normalizes
feit_report_type Feit.E8RealOddOriginalConjugatorNormalizerR50.original_rational_coprime_conjugator
feit_report_type Feit.E8RealOddOriginalUnipotentTransportR50.Source
feit_report_type Feit.E8RealOddOriginalUnipotentTransportR50.Source.mk
feit_report_type Feit.E8RealOddOriginalPairOrbitsR50.CentralSeries
feit_report_type Feit.E8RealOddOriginalPairOrbitsR50.CentralSeries.mk
feit_report_type Feit.E8RealOddOriginalReturnComparisonR50.JordanSource
feit_report_type Feit.E8RealOddOriginalReturnComparisonR50.JordanSource.mk
set_option pp.proofs true in
#print Feit.E8RealOddOriginalPairOrbitsR50.original_pair_orbits
set_option pp.proofs true in
#print Feit.E8RealOddOriginalReturnComparisonR50.original_combined_return

run_cmd do
  let environment ← getEnv
  for moduleName in #[
      `Feit.E8RealOddOriginalUnipotentTransportR50,
      `Feit.E8RealOddOriginalInducedReturnsR50,
      `Feit.E8RealOddOriginalPairOrbitsR50,
      `Feit.E8RealOddOriginalTwistReturnsR50,
      `Feit.E8RealOddOriginalReturnComparisonR50,
      `Feit.E8RealOddOriginalConjugatorNormalizerR50] do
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
