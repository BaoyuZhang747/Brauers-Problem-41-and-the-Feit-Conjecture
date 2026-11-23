import Feit.AxiomGate
import Feit.E8NonsplitOriginalCentreRanksR51

/-! First new-only audit of original rational centre matrices and ranks.
All public stored values/types; theorem-only limited conclusion controls.
The earlier integral-root audit is retained without replay. Exact successful
mathematical parent and geometric source application remain separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8NonsplitOriginalCentreRanksR51.QVec,
    `Feit.E8NonsplitOriginalCentreRanksR51.simpleQ,
    `Feit.E8NonsplitOriginalCentreRanksR51.centreQ,
    `Feit.E8NonsplitOriginalCentreRanksR51.bQ,
    `Feit.E8NonsplitOriginalCentreRanksR51.cQ,
    `Feit.E8NonsplitOriginalCentreRanksR51.longestQ,
    `Feit.E8NonsplitOriginalCentreRanksR51.plane,
    `Feit.E8NonsplitOriginalCentreRanksR51.rootsSix,
    `Feit.E8NonsplitOriginalCentreRanksR51.leviCentre,
    `Feit.E8NonsplitOriginalCentreRanksR51.fixedCentre,
    `Feit.E8NonsplitOriginalCentreRanksR51.standardCentre,
    `Feit.E8NonsplitOriginalCentreRanksR51.ambientCentre,
    `Feit.E8NonsplitOriginalCentreRanksR51.original_levi_centre_plane,
    `Feit.E8NonsplitOriginalCentreRanksR51.original_longest_on_centre,
    `Feit.E8NonsplitOriginalCentreRanksR51.original_extra_root_pairings,
    `Feit.E8NonsplitOriginalCentreRanksR51.plane_zero_eq_smul,
    `Feit.E8NonsplitOriginalCentreRanksR51.centreQ_ne_zero,
    `Feit.E8NonsplitOriginalCentreRanksR51.original_fixed_centre_eq_line,
    `Feit.E8NonsplitOriginalCentreRanksR51.original_standard_centre_eq_line,
    `Feit.E8NonsplitOriginalCentreRanksR51.original_fixed_and_standard_rank_one,
    `Feit.E8NonsplitOriginalCentreRanksR51.original_ambient_centre_eq_bot,
    `Feit.E8NonsplitOriginalCentreRanksR51.original_ambient_rank_zero] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8NonsplitOriginalCentreRanksR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.original_levi_centre_plane
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.original_longest_on_centre
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.original_extra_root_pairings
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.plane_zero_eq_smul
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.centreQ_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.original_fixed_centre_eq_line
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.original_standard_centre_eq_line
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.original_fixed_and_standard_rank_one
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.original_ambient_centre_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCentreRanksR51.original_ambient_rank_zero
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.QVec
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.simpleQ
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.centreQ
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.bQ
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.cQ
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.longestQ
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.plane
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.rootsSix
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.leviCentre
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.fixedCentre
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.standardCentre
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.ambientCentre
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.original_levi_centre_plane
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.original_longest_on_centre
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.original_extra_root_pairings
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.plane_zero_eq_smul
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.centreQ_ne_zero
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.original_fixed_centre_eq_line
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.original_standard_centre_eq_line
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.original_fixed_and_standard_rank_one
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.original_ambient_centre_eq_bot
feit_report_type Feit.E8NonsplitOriginalCentreRanksR51.original_ambient_rank_zero

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8NonsplitOriginalCentreRanksR51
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
