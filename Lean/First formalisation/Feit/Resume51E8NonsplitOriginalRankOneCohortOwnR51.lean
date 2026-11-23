import Feit.AxiomGate
import Feit.E8NonsplitOriginalCarrierR51
import Feit.E8NonsplitOriginalInductionR51
import Feit.E8NonsplitOriginalRankOneCallerR51
import Feit.E8NonsplitOriginalHCNonrealR51
import Feit.E8NonsplitOriginalHCLabelsR51

/-! First new-only audit of original carrier, induction, per-label rank-one
conclusion and HC nonreality. All twenty stored values; no prior replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8NonsplitOriginalCarrierR51.original_intersection_subgroup,
      `Feit.E8NonsplitOriginalCarrierR51.parabolicEquiv,
      `Feit.E8NonsplitOriginalCarrierR51.lowerCharacter,
      `Feit.E8NonsplitOriginalCarrierR51.original_lower_values,
      `Feit.E8NonsplitOriginalCarrierR51.original_lower_field,
      `Feit.E8NonsplitOriginalCarrierR51.original_lower_invariance,
      `Feit.E8NonsplitOriginalInductionR51.original_normal_membership,
      `Feit.E8NonsplitOriginalInductionR51.upperCharacter,
      `Feit.E8NonsplitOriginalInductionR51.original_upper_values,
      `Feit.E8NonsplitOriginalInductionR51.original_upper_degree,
      `Feit.E8NonsplitOriginalInductionR51.original_induced_trace,
      `Feit.E8NonsplitOriginalInductionR51.original_two_constituents,
      `Feit.E8NonsplitOriginalRankOneCallerR51.original_rank_one_constituent,
      `Feit.E8NonsplitOriginalHCNonrealR51.constituent_of_two_sum,
      `Feit.E8NonsplitOriginalHCNonrealR51.original_hc_nonreal,
      `Feit.E8NonsplitOriginalHCLabelsR51.originalHC,
      `Feit.E8NonsplitOriginalHCLabelsR51.original_hc_in_series,
      `Feit.E8NonsplitOriginalHCLabelsR51.original_hc_injective,
      `Feit.E8NonsplitOriginalHCLabelsR51.original_hc_noncuspidal,
      `Feit.E8NonsplitOriginalHCLabelsR51.original_inflated_conjugate] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.E8NonsplitOriginalCarrierR51
feit_assert_module_axioms Feit.E8NonsplitOriginalInductionR51
feit_assert_module_axioms Feit.E8NonsplitOriginalRankOneCallerR51
feit_assert_module_axioms Feit.E8NonsplitOriginalHCNonrealR51
feit_assert_module_axioms Feit.E8NonsplitOriginalHCLabelsR51

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E8NonsplitOriginalCarrierR51,
    `Feit.E8NonsplitOriginalInductionR51,
    `Feit.E8NonsplitOriginalRankOneCallerR51,
    `Feit.E8NonsplitOriginalHCNonrealR51,
    `Feit.E8NonsplitOriginalHCLabelsR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName}: {declaration} kind={kind}"


feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCarrierR51.original_intersection_subgroup
feit_report_type Feit.E8NonsplitOriginalCarrierR51.original_intersection_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCarrierR51.parabolicEquiv
feit_report_type Feit.E8NonsplitOriginalCarrierR51.parabolicEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCarrierR51.lowerCharacter
feit_report_type Feit.E8NonsplitOriginalCarrierR51.lowerCharacter
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCarrierR51.original_lower_values
feit_report_type Feit.E8NonsplitOriginalCarrierR51.original_lower_values
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCarrierR51.original_lower_field
feit_report_type Feit.E8NonsplitOriginalCarrierR51.original_lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCarrierR51.original_lower_invariance
feit_report_type Feit.E8NonsplitOriginalCarrierR51.original_lower_invariance
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalInductionR51.original_normal_membership
feit_report_type Feit.E8NonsplitOriginalInductionR51.original_normal_membership
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalInductionR51.upperCharacter
feit_report_type Feit.E8NonsplitOriginalInductionR51.upperCharacter
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalInductionR51.original_upper_values
feit_report_type Feit.E8NonsplitOriginalInductionR51.original_upper_values
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalInductionR51.original_upper_degree
feit_report_type Feit.E8NonsplitOriginalInductionR51.original_upper_degree
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalInductionR51.original_induced_trace
feit_report_type Feit.E8NonsplitOriginalInductionR51.original_induced_trace
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalInductionR51.original_two_constituents
feit_report_type Feit.E8NonsplitOriginalInductionR51.original_two_constituents
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalRankOneCallerR51.original_rank_one_constituent
feit_report_type Feit.E8NonsplitOriginalRankOneCallerR51.original_rank_one_constituent
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalHCNonrealR51.constituent_of_two_sum
feit_report_type Feit.E8NonsplitOriginalHCNonrealR51.constituent_of_two_sum
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalHCNonrealR51.original_hc_nonreal
feit_report_type Feit.E8NonsplitOriginalHCNonrealR51.original_hc_nonreal
set_option pp.proofs true in
#print Feit.E8NonsplitOriginalRankOneCallerR51.original_rank_one_constituent
set_option pp.proofs true in
#print Feit.E8NonsplitOriginalHCNonrealR51.original_hc_nonreal

feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalHCLabelsR51.originalHC
feit_report_type Feit.E8NonsplitOriginalHCLabelsR51.originalHC
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalHCLabelsR51.original_hc_in_series
feit_report_type Feit.E8NonsplitOriginalHCLabelsR51.original_hc_in_series
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalHCLabelsR51.original_hc_injective
feit_report_type Feit.E8NonsplitOriginalHCLabelsR51.original_hc_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalHCLabelsR51.original_hc_noncuspidal
feit_report_type Feit.E8NonsplitOriginalHCLabelsR51.original_hc_noncuspidal
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalHCLabelsR51.original_inflated_conjugate
feit_report_type Feit.E8NonsplitOriginalHCLabelsR51.original_inflated_conjugate
