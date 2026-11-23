import Feit.AxiomGate
import Feit.E6TwistedTwoOriginalWitnessR46
import Feit.E6TwistedCuspidalOriginalWitnessR46
import Feit.E6OriginalParabolicCoverWitnessR46
import Feit.E6OriginalInnerLiftR46
import Feit.E6OriginalCompatibleAutTransportR46
import Feit.E6TwistedOriginalParabolicCompatibleR46

/-! New-only controls for the original twisted E6 cuspidal witnesses and
their literal proper-cover lower subgroup/full-Aut common return. The raw
cuspidal caller constructs the witnesses from its published input packet;
intermediate witness/transport lemmas retain their stated hypotheses.
The name parabolic denotes the printed subgroup preimage. Its identification
with the manuscript parabolic is an explicit geometric source application.
These limited direct-premise/serialized/axiom checks do not establish input
inhabitation, sharp fields or global manuscript closure. No old audit replay.
Admit only after all six exact new mathematical parents actually pass. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E6TwistedTwoOriginalWitnessR46.original_two_compatible_witnesses, `Feit.E6TwistedCuspidalOriginalWitnessR46.original_cuspidal_compatible_witnesses, `Feit.E6OriginalParabolicCoverWitnessR46.projection_surjective, `Feit.E6OriginalParabolicCoverWitnessR46.parabolic_proper, `Feit.E6OriginalParabolicCoverWitnessR46.coverLower_field, `Feit.E6OriginalParabolicCoverWitnessR46.coverLower_character, `Feit.E6OriginalParabolicCoverWitnessR46.original_rational_parabolic_lower, `Feit.E6OriginalParabolicCoverWitnessR46.inner_mem_lowerActor, `Feit.E6OriginalParabolicCoverWitnessR46.actorExtension_field, `Feit.E6OriginalParabolicCoverWitnessR46.actorExtension_inner_character, `Feit.E6OriginalParabolicCoverWitnessR46.parabolic, `Feit.E6OriginalParabolicCoverWitnessR46.projection, `Feit.E6OriginalParabolicCoverWitnessR46.coverLower, `Feit.E6OriginalParabolicCoverWitnessR46.lowerActor, `Feit.E6OriginalParabolicCoverWitnessR46.actorExtension, `Feit.E6OriginalInnerLiftR46.original_inner_lift, `Feit.E6OriginalCompatibleAutTransportR46.lower_inverse_coe, `Feit.E6OriginalCompatibleAutTransportR46.commonLine_lower, `Feit.E6OriginalCompatibleAutTransportR46.upper_irr, `Feit.E6OriginalCompatibleAutTransportR46.lower_irr, `Feit.E6OriginalCompatibleAutTransportR46.original_full_aut_common_return, `Feit.E6OriginalCompatibleAutTransportR46.commonLine_inner, `Feit.E6OriginalCompatibleAutTransportR46.upper, `Feit.E6OriginalCompatibleAutTransportR46.commonLine, `Feit.E6TwistedOriginalParabolicCompatibleR46.original_cuspidal_parabolic_compatible, `Feit.E6TwistedOriginalParabolicCompatibleR46.ProperCompatibleConclusion] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedTwoOriginalWitnessR46
feit_assert_module_axioms Feit.E6TwistedCuspidalOriginalWitnessR46
feit_assert_module_axioms Feit.E6OriginalParabolicCoverWitnessR46
feit_assert_module_axioms Feit.E6OriginalInnerLiftR46
feit_assert_module_axioms Feit.E6OriginalCompatibleAutTransportR46
feit_assert_module_axioms Feit.E6TwistedOriginalParabolicCompatibleR46

feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoOriginalWitnessR46.original_two_compatible_witnesses
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedCuspidalOriginalWitnessR46.original_cuspidal_compatible_witnesses
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalParabolicCoverWitnessR46.projection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalParabolicCoverWitnessR46.parabolic_proper
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalParabolicCoverWitnessR46.coverLower_field
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalParabolicCoverWitnessR46.coverLower_character
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalParabolicCoverWitnessR46.original_rational_parabolic_lower
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalParabolicCoverWitnessR46.inner_mem_lowerActor
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalParabolicCoverWitnessR46.actorExtension_field
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalParabolicCoverWitnessR46.actorExtension_inner_character
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalInnerLiftR46.original_inner_lift
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCompatibleAutTransportR46.lower_inverse_coe
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCompatibleAutTransportR46.commonLine_lower
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCompatibleAutTransportR46.upper_irr
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCompatibleAutTransportR46.lower_irr
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCompatibleAutTransportR46.original_full_aut_common_return
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCompatibleAutTransportR46.commonLine_inner
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalParabolicCompatibleR46.original_cuspidal_parabolic_compatible

feit_report_type Feit.E6TwistedTwoOriginalWitnessR46.original_two_compatible_witnesses
feit_report_type Feit.E6TwistedCuspidalOriginalWitnessR46.original_cuspidal_compatible_witnesses
feit_report_type Feit.E6OriginalInnerLiftR46.original_inner_lift
feit_report_type Feit.E6OriginalCompatibleAutTransportR46.original_full_aut_common_return
feit_report_type Feit.E6TwistedOriginalParabolicCompatibleR46.original_cuspidal_parabolic_compatible

#print Feit.E6OriginalParabolicCoverWitnessR46.parabolic
#print Feit.E6OriginalParabolicCoverWitnessR46.lowerActor
#print Feit.E6OriginalCompatibleAutTransportR46.commonLine
#print Feit.E6TwistedOriginalParabolicCompatibleR46.ProperCompatibleConclusion

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedTwoOriginalWitnessR46, `Feit.E6TwistedCuspidalOriginalWitnessR46, `Feit.E6OriginalParabolicCoverWitnessR46, `Feit.E6OriginalInnerLiftR46, `Feit.E6OriginalCompatibleAutTransportR46, `Feit.E6TwistedOriginalParabolicCompatibleR46] do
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
