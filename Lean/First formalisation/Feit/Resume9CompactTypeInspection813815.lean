import Feit.SourceMixedVaryingLangR8
import Feit.SkewLeviCoverCharacterTransportR9
import Feit.SourceMixedOriginalSignedPairingR8

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.SourceMixedVaryingLangR8.Linear.lower_normalizes
#check @Feit.SourceMixedVaryingLangR8.Linear.action_on_lift
#check @Feit.SourceMixedVaryingLangR8.Unitary.lower_normalizes
#check @Feit.SourceMixedVaryingLangR8.Unitary.action_on_lift
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingLangR8 `Feit.SourceMixedVaryingLangR8.Linear.special_mem_cover
  unless declaration.toString == "_private.Feit.SourceMixedVaryingLangR8.0.Feit.SourceMixedVaryingLangR8.Linear.special_mem_cover" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingLangR8 `Feit.SourceMixedVaryingLangR8.Unitary.special_mem_cover
  unless declaration.toString == "_private.Feit.SourceMixedVaryingLangR8.0.Feit.SourceMixedVaryingLangR8.Unitary.special_mem_cover" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceMixedVaryingLangR8.Linear.lowerRestriction
#check @Feit.SourceMixedVaryingLangR8.Linear.powerSymmetry
#check @Feit.SourceMixedVaryingLangR8.Linear.locus
#check @Feit.SourceMixedVaryingLangR8.Linear.action
#check @Feit.SourceMixedVaryingLangR8.Unitary.lowerRestriction
#check @Feit.SourceMixedVaryingLangR8.Unitary.powerSymmetry
#check @Feit.SourceMixedVaryingLangR8.Unitary.locus
#check @Feit.SourceMixedVaryingLangR8.Unitary.action
#check @Feit.SourceMixedVaryingLangR8.Linear.torusFintype
#check @Feit.SourceMixedVaryingLangR8.Linear.overFiniteLimits
#check @Feit.SourceMixedVaryingLangR8.Linear.groupFiniteLimits
#check @Feit.SourceMixedVaryingLangR8.Unitary.torusFintype
#check @Feit.SourceMixedVaryingLangR8.Unitary.overFiniteLimits
#check @Feit.SourceMixedVaryingLangR8.Unitary.groupFiniteLimits
#check @Feit.SkewLeviCoverCharacterTransportR9.normal_conjugation
#check @Feit.SkewLeviCoverCharacterTransportR9.lower_conjugation
#check @Feit.SkewLeviCoverCharacterTransportR9.proper
#check @Feit.SkewLeviCoverCharacterTransportR9.upper_invariant
#check @Feit.SkewLeviCoverCharacterTransportR9.lower_invariant
#check @Feit.SkewLeviCoverCharacterTransportR9.fields
#check @Feit.SkewLeviCoverCharacterTransportR9.lowerEquiv
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedOriginalSignedPairingR8 `Feit.SourceMixedOriginalSignedPairingR8.pairing_transport
  unless declaration.toString == "_private.Feit.SourceMixedOriginalSignedPairingR8.0.Feit.SourceMixedOriginalSignedPairingR8.pairing_transport" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceMixedOriginalSignedPairingR8.Linear.original_normal_pairing_one
#check @Feit.SourceMixedOriginalSignedPairingR8.Unitary.original_normal_pairing_one
#check @Feit.SourceMixedOriginalSignedPairingR8.Linear.overFiniteLimits
#check @Feit.SourceMixedOriginalSignedPairingR8.Linear.groupFiniteLimits
#check @Feit.SourceMixedOriginalSignedPairingR8.Linear.torusFintype
#check @Feit.SourceMixedOriginalSignedPairingR8.Linear.specialNormal
#check @Feit.SourceMixedOriginalSignedPairingR8.Unitary.overFiniteLimits
#check @Feit.SourceMixedOriginalSignedPairingR8.Unitary.groupFiniteLimits
#check @Feit.SourceMixedOriginalSignedPairingR8.Unitary.torusFintype
#check @Feit.SourceMixedOriginalSignedPairingR8.Unitary.finiteSpecial
#check @Feit.SourceMixedOriginalSignedPairingR8.Unitary.specialNormal
