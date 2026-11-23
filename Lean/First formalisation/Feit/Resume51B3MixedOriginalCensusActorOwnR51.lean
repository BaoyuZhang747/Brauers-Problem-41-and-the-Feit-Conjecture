import Feit.AxiomGate
import Feit.B3MixedOriginalCensusR51
import Feit.B3MixedOriginalNaturalActorR51

/-! First new-only original mixed census and natural actor audit. Eleven stored values/types, eight limited direct controls and two complete inventories/axiom gates. Original split/folded source identifications and quotient/lift squares remain precise application gates; no old audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.B3MixedOriginalCensusR51.splitSwap,
    `Feit.B3MixedOriginalCensusR51.splitRep,
    `Feit.B3MixedOriginalCensusR51.splitIndex,
    `Feit.B3MixedOriginalCensusR51.splitSwap_involutive,
    `Feit.B3MixedOriginalCensusR51.splitIndex_rep,
    `Feit.B3MixedOriginalCensusR51.splitIndex_swap,
    `Feit.B3MixedOriginalCensusR51.splitRep_exhausts,
    `Feit.B3MixedOriginalCensusR51.original_split_five,
    `Feit.B3MixedOriginalCensusR51.original_folded_four,
    `Feit.B3MixedOriginalCensusR51.original_two_series_nine,
    `Feit.B3MixedOriginalNaturalActorR51.exists_original_full_actor] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3MixedOriginalCensusR51
feit_assert_module_axioms Feit.B3MixedOriginalNaturalActorR51
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCensusR51.splitSwap_involutive
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCensusR51.splitIndex_rep
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCensusR51.splitIndex_swap
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCensusR51.splitRep_exhausts
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCensusR51.original_split_five
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCensusR51.original_folded_four
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCensusR51.original_two_series_nine
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalNaturalActorR51.exists_original_full_actor
feit_report_type Feit.B3MixedOriginalCensusR51.splitSwap
feit_report_type Feit.B3MixedOriginalCensusR51.splitRep
feit_report_type Feit.B3MixedOriginalCensusR51.splitIndex
feit_report_type Feit.B3MixedOriginalCensusR51.splitSwap_involutive
feit_report_type Feit.B3MixedOriginalCensusR51.splitIndex_rep
feit_report_type Feit.B3MixedOriginalCensusR51.splitIndex_swap
feit_report_type Feit.B3MixedOriginalCensusR51.splitRep_exhausts
feit_report_type Feit.B3MixedOriginalCensusR51.original_split_five
feit_report_type Feit.B3MixedOriginalCensusR51.original_folded_four
feit_report_type Feit.B3MixedOriginalCensusR51.original_two_series_nine
feit_report_type Feit.B3MixedOriginalNaturalActorR51.exists_original_full_actor

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.B3MixedOriginalCensusR51,
    `Feit.B3MixedOriginalNaturalActorR51] do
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
