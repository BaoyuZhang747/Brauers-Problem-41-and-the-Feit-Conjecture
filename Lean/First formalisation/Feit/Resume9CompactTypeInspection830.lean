import Feit.SourceMixedOriginalCommonCoverR9

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedOriginalCommonCoverR9 `Feit.SourceMixedOriginalCommonCoverR9.invariant_transport
  unless declaration.toString == "_private.Feit.SourceMixedOriginalCommonCoverR9.0.Feit.SourceMixedOriginalCommonCoverR9.invariant_transport" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedOriginalCommonCoverR9 `Feit.SourceMixedOriginalCommonCoverR9.lower_invariant_transport
  unless declaration.toString == "_private.Feit.SourceMixedOriginalCommonCoverR9.0.Feit.SourceMixedOriginalCommonCoverR9.lower_invariant_transport" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceMixedOriginalCommonCoverR9.Linear.original_finite_common_cover
#check @Feit.SourceMixedOriginalCommonCoverR9.Unitary.original_finite_common_cover
#check @Feit.SourceMixedOriginalCommonCoverR9.Linear.overFiniteLimits
#check @Feit.SourceMixedOriginalCommonCoverR9.Linear.groupFiniteLimits
#check @Feit.SourceMixedOriginalCommonCoverR9.Linear.torusFintype
#check @Feit.SourceMixedOriginalCommonCoverR9.Linear.specialNormal
#check @Feit.SourceMixedOriginalCommonCoverR9.Unitary.overFiniteLimits
#check @Feit.SourceMixedOriginalCommonCoverR9.Unitary.groupFiniteLimits
#check @Feit.SourceMixedOriginalCommonCoverR9.Unitary.torusFintype
#check @Feit.SourceMixedOriginalCommonCoverR9.Unitary.finiteSpecial
#check @Feit.SourceMixedOriginalCommonCoverR9.Unitary.specialNormal
