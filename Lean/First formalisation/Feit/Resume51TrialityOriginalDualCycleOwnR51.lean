import Feit.AxiomGate
import Feit.TrialityOriginalDualCycleR51

/-! First new-only dual opposite-cycle audit. Retained skew proofs are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.TrialityOriginalDualCycleR51.dualPhi,
    `Feit.TrialityOriginalDualCycleR51.dualAlpha,
    `Feit.TrialityOriginalDualCycleR51.dualTuple,
    `Feit.TrialityOriginalDualCycleR51.dual_phi_last,
    `Feit.TrialityOriginalDualCycleR51.dual_phi_cast,
    `Feit.TrialityOriginalDualCycleR51.dual_tuple_projection,
    `Feit.TrialityOriginalDualCycleR51.dual_tuple_first,
    `Feit.TrialityOriginalDualCycleR51.dual_fixed_coordinates,
    `Feit.TrialityOriginalDualCycleR51.dual_first_fixed,
    `Feit.TrialityOriginalDualCycleR51.dual_tuple_fixed,
    `Feit.TrialityOriginalDualCycleR51.dual_reconstruct,
    `Feit.TrialityOriginalDualCycleR51.fixedEquiv,
    `Feit.TrialityOriginalDualCycleR51.fixedEquiv_first,
    `Feit.TrialityOriginalDualCycleR51.fixedEquiv_symm_first] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalDualCycleR51
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.dual_phi_last
feit_report_type Feit.TrialityOriginalDualCycleR51.dual_phi_last
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.dual_phi_cast
feit_report_type Feit.TrialityOriginalDualCycleR51.dual_phi_cast
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.dual_tuple_projection
feit_report_type Feit.TrialityOriginalDualCycleR51.dual_tuple_projection
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.dual_tuple_first
feit_report_type Feit.TrialityOriginalDualCycleR51.dual_tuple_first
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.dual_fixed_coordinates
feit_report_type Feit.TrialityOriginalDualCycleR51.dual_fixed_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.dual_first_fixed
feit_report_type Feit.TrialityOriginalDualCycleR51.dual_first_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.dual_tuple_fixed
feit_report_type Feit.TrialityOriginalDualCycleR51.dual_tuple_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.dual_reconstruct
feit_report_type Feit.TrialityOriginalDualCycleR51.dual_reconstruct
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.fixedEquiv_first
feit_report_type Feit.TrialityOriginalDualCycleR51.fixedEquiv_first
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCycleR51.fixedEquiv_symm_first
feit_report_type Feit.TrialityOriginalDualCycleR51.fixedEquiv_symm_first
feit_report_type Feit.TrialityOriginalDualCycleR51.dualPhi
feit_report_type Feit.TrialityOriginalDualCycleR51.dualAlpha
feit_report_type Feit.TrialityOriginalDualCycleR51.dualTuple
feit_report_type Feit.TrialityOriginalDualCycleR51.fixedEquiv

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalDualCycleR51
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
