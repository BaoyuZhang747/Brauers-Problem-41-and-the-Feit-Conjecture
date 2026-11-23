import Feit.AxiomGate
import Feit.E6TwistedRationalFullAutConclusionR47
import Feit.E6TwistedOriginalFullAutBranchesR47
import Feit.E6TwistedOriginalCoverProjectionR48
import Feit.E6TwistedOriginalSubpacketCensusR48
import Feit.E6TwistedOriginalCoverConclusionsR48

/-! Focused new-only serialized declaration, axiom and limited direct-premise
checks for the original twisted covering-series assembly. These checks do
not establish inhabitation of the published input packets, sharp fields,
or completion of the full manuscript. Admit only after all five new
mathematical modules have actual native pass receipts. No old audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E6TwistedRationalFullAutConclusionR47.original_principal_rational_full_aut, `Feit.E6TwistedOriginalFullAutBranchesR47.original_twisted_full_aut_branches, `Feit.E6TwistedOriginalCoverProjectionR48.packetProjection_surjective, `Feit.E6TwistedOriginalCoverProjectionR48.packetProjection_value, `Feit.E6TwistedOriginalCoverProjectionR48.packetProjection_kernel, `Feit.E6TwistedOriginalSubpacketCensusR48.original_principal_subpacket_card, `Feit.E6TwistedOriginalSubpacketCensusR48.original_cuspidal_subpacket_card, `Feit.E6TwistedOriginalCoverConclusionsR48.original_twisted_cover_conclusions, `Feit.E6TwistedRationalFullAutConclusionR47.RationalFullAutConclusion, `Feit.E6TwistedOriginalCoverProjectionR48.packetProjection] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedRationalFullAutConclusionR47
feit_assert_module_axioms Feit.E6TwistedOriginalFullAutBranchesR47
feit_assert_module_axioms Feit.E6TwistedOriginalCoverProjectionR48
feit_assert_module_axioms Feit.E6TwistedOriginalSubpacketCensusR48
feit_assert_module_axioms Feit.E6TwistedOriginalCoverConclusionsR48

feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedRationalFullAutConclusionR47.original_principal_rational_full_aut
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalFullAutBranchesR47.original_twisted_full_aut_branches
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalCoverProjectionR48.packetProjection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalCoverProjectionR48.packetProjection_value
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalCoverProjectionR48.packetProjection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalSubpacketCensusR48.original_principal_subpacket_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalSubpacketCensusR48.original_cuspidal_subpacket_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalCoverConclusionsR48.original_twisted_cover_conclusions

feit_report_type Feit.E6TwistedRationalFullAutConclusionR47.original_principal_rational_full_aut
feit_report_type Feit.E6TwistedOriginalFullAutBranchesR47.original_twisted_full_aut_branches
feit_report_type Feit.E6TwistedOriginalCoverConclusionsR48.original_twisted_cover_conclusions

#print Feit.E6TwistedRationalFullAutConclusionR47.RationalFullAutConclusion
#print Feit.E6TwistedOriginalCoverProjectionR48.packetProjection

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedRationalFullAutConclusionR47, `Feit.E6TwistedOriginalFullAutBranchesR47, `Feit.E6TwistedOriginalCoverProjectionR48, `Feit.E6TwistedOriginalSubpacketCensusR48, `Feit.E6TwistedOriginalCoverConclusionsR48] do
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
