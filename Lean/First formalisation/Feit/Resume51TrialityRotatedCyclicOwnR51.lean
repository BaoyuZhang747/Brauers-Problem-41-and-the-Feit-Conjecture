import Feit.AxiomGate
import Feit.TrialityOriginalRotatedPointsR51
import Feit.TrialityOriginalEtaCyclicR51

/-! First audit of the literal original rotated fixed-point and cyclic eta
coordinates. No earlier chosen-radical or primary action audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.TrialityOriginalRotatedPointsR51.originalF,
    `Feit.TrialityOriginalRotatedPointsR51.originalPhi,
    `Feit.TrialityOriginalRotatedPointsR51.originalEta,
    `Feit.TrialityOriginalRotatedPointsR51.original_power,
    `Feit.TrialityOriginalRotatedPointsR51.original_phi_zero,
    `Feit.TrialityOriginalRotatedPointsR51.original_phi_factor,
    `Feit.TrialityOriginalRotatedPointsR51.originalEmbedding,
    `Feit.TrialityOriginalRotatedPointsR51.original_embedding_fixed,
    `Feit.TrialityOriginalRotatedPointsR51.original_embedding_injective,
    `Feit.TrialityOriginalRotatedPointsR51.original_embedding_is_fixedIso,
    `Feit.TrialityOriginalRotatedPointsR51.original_eta_point,
    `Feit.TrialityOriginalRotatedPointsR51.original_eta_commutes,
    `Feit.TrialityOriginalEtaCyclicR51.diagonalActor,
    `Feit.TrialityOriginalEtaCyclicR51.eta_full_power,
    `Feit.TrialityOriginalEtaCyclicR51.eta_period,
    `Feit.TrialityOriginalEtaCyclicR51.eta_power_point,
    `Feit.TrialityOriginalEtaCyclicR51.phi_period,
    `Feit.TrialityOriginalEtaCyclicR51.geometricAction,
    `Feit.TrialityOriginalEtaCyclicR51.finiteAction,
    `Feit.TrialityOriginalEtaCyclicR51.original_cyclic_point,
    `Feit.TrialityOriginalEtaCyclicR51.eta_power_commutes,
    `Feit.TrialityOriginalEtaCyclicR51.original_cyclic_commutes] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalRotatedPointsR51
feit_assert_module_axioms Feit.TrialityOriginalEtaCyclicR51

feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRotatedPointsR51.original_power
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRotatedPointsR51.original_phi_zero
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRotatedPointsR51.original_phi_factor
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRotatedPointsR51.original_embedding_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRotatedPointsR51.original_embedding_injective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRotatedPointsR51.original_embedding_is_fixedIso
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRotatedPointsR51.original_eta_point
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRotatedPointsR51.original_eta_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalEtaCyclicR51.eta_full_power
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalEtaCyclicR51.eta_period
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalEtaCyclicR51.eta_power_point
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalEtaCyclicR51.phi_period
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalEtaCyclicR51.original_cyclic_point
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalEtaCyclicR51.eta_power_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalEtaCyclicR51.original_cyclic_commutes
feit_report_type Feit.TrialityOriginalRotatedPointsR51.originalF
feit_report_type Feit.TrialityOriginalRotatedPointsR51.originalPhi
feit_report_type Feit.TrialityOriginalRotatedPointsR51.originalEta
feit_report_type Feit.TrialityOriginalRotatedPointsR51.original_power
feit_report_type Feit.TrialityOriginalRotatedPointsR51.original_phi_zero
feit_report_type Feit.TrialityOriginalRotatedPointsR51.original_phi_factor
feit_report_type Feit.TrialityOriginalRotatedPointsR51.originalEmbedding
feit_report_type Feit.TrialityOriginalRotatedPointsR51.original_embedding_fixed
feit_report_type Feit.TrialityOriginalRotatedPointsR51.original_embedding_injective
feit_report_type Feit.TrialityOriginalRotatedPointsR51.original_embedding_is_fixedIso
feit_report_type Feit.TrialityOriginalRotatedPointsR51.original_eta_point
feit_report_type Feit.TrialityOriginalRotatedPointsR51.original_eta_commutes
feit_report_type Feit.TrialityOriginalEtaCyclicR51.diagonalActor
feit_report_type Feit.TrialityOriginalEtaCyclicR51.eta_full_power
feit_report_type Feit.TrialityOriginalEtaCyclicR51.eta_period
feit_report_type Feit.TrialityOriginalEtaCyclicR51.eta_power_point
feit_report_type Feit.TrialityOriginalEtaCyclicR51.phi_period
feit_report_type Feit.TrialityOriginalEtaCyclicR51.geometricAction
feit_report_type Feit.TrialityOriginalEtaCyclicR51.finiteAction
feit_report_type Feit.TrialityOriginalEtaCyclicR51.original_cyclic_point
feit_report_type Feit.TrialityOriginalEtaCyclicR51.eta_power_commutes
feit_report_type Feit.TrialityOriginalEtaCyclicR51.original_cyclic_commutes

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalRotatedPointsR51, `Feit.TrialityOriginalEtaCyclicR51] do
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

set_option pp.proofs true in
#print Feit.TrialityOriginalRotatedPointsR51.original_eta_point
set_option pp.proofs true in
#print Feit.TrialityOriginalEtaCyclicR51.original_cyclic_point
