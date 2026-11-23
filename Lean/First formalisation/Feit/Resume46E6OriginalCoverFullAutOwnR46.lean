import Feit.AxiomGate
import Feit.E6CoverInvolutionCentralScalarR46
import Feit.E6OriginalCoverInvolutionConclusionR46
import Feit.E6TwistedOriginalFullActorModelR46
import Feit.E6FullAutomorphismModelTransportR46
import Feit.E6TwistedOriginalFullAutR46
import Feit.E6OriginalSplitFullAutR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! New-only native applications: actual covering count/centre inference
and explicit rational model on literal full Aut(N). The precise source
boundaries remain independently recorded; these are limited structural
and axiom controls, not a global verification replay. -/

run_cmd do
  for declaration in #[`Feit.E6CoverInvolutionCentralScalarR46.CentreTrivial, `Feit.E6CoverInvolutionCentralScalarR46.scalar_trivial, `Feit.E6CoverInvolutionCentralScalarR46.original_series_centre_trivial, `Feit.E6CoverInvolutionCentralScalarR46.original_series_eq_range, `Feit.E6CoverInvolutionCentralScalarR46.original_series_card_and_centre, `Feit.E6OriginalCoverInvolutionConclusionR46.original_cover_involution_two, `Feit.E6TwistedOriginalFullActorModelR46.fullActorModel, `Feit.E6TwistedOriginalFullActorModelR46.original_twisted_full_actor_model, `Feit.E6FullAutomorphismModelTransportR46.original_stabilizer_top, `Feit.E6FullAutomorphismModelTransportR46.fullGroupEquiv, `Feit.E6FullAutomorphismModelTransportR46.fullGroupModel, `Feit.E6FullAutomorphismModelTransportR46.model_on_full_automorphism_group, `Feit.E6TwistedOriginalFullAutR46.original_twisted_full_aut, `Feit.E6OriginalSplitFullAutR46.FullAutConclusion, `Feit.E6OriginalSplitFullAutR46.original_split_full_aut] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.E6CoverInvolutionCentralScalarR46
feit_assert_module_axioms Feit.E6OriginalCoverInvolutionConclusionR46
feit_assert_module_axioms Feit.E6TwistedOriginalFullActorModelR46
feit_assert_module_axioms Feit.E6FullAutomorphismModelTransportR46
feit_assert_module_axioms Feit.E6TwistedOriginalFullAutR46
feit_assert_module_axioms Feit.E6OriginalSplitFullAutR46

feit_assert_no_direct_conclusion_hypothesis Feit.E6CoverInvolutionCentralScalarR46.scalar_trivial
feit_assert_no_direct_conclusion_hypothesis Feit.E6CoverInvolutionCentralScalarR46.original_series_centre_trivial
feit_assert_no_direct_conclusion_hypothesis Feit.E6CoverInvolutionCentralScalarR46.original_series_eq_range
feit_assert_no_direct_conclusion_hypothesis Feit.E6CoverInvolutionCentralScalarR46.original_series_card_and_centre
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverInvolutionConclusionR46.original_cover_involution_two
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalFullActorModelR46.original_twisted_full_actor_model
feit_assert_no_direct_conclusion_hypothesis Feit.E6FullAutomorphismModelTransportR46.original_stabilizer_top
feit_assert_no_direct_conclusion_hypothesis Feit.E6FullAutomorphismModelTransportR46.model_on_full_automorphism_group
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalFullAutR46.original_twisted_full_aut
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalSplitFullAutR46.original_split_full_aut

feit_report_type Feit.E6OriginalCoverInvolutionConclusionR46.original_cover_involution_two
feit_report_type Feit.E6TwistedOriginalFullAutR46.original_twisted_full_aut

#print Feit.E6OriginalSplitFullAutR46.FullAutConclusion

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6CoverInvolutionCentralScalarR46, `Feit.E6OriginalCoverInvolutionConclusionR46, `Feit.E6TwistedOriginalFullActorModelR46, `Feit.E6FullAutomorphismModelTransportR46, `Feit.E6TwistedOriginalFullAutR46, `Feit.E6OriginalSplitFullAutR46] do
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
