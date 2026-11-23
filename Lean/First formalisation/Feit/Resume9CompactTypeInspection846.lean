import Feit.SourceMixedOriginalIntersectionProperR9

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedOriginalIntersectionProperR9 `Feit.SourceMixedOriginalIntersectionProperR9.intersection_lt_of_square
  unless declaration.toString == "_private.Feit.SourceMixedOriginalIntersectionProperR9.0.Feit.SourceMixedOriginalIntersectionProperR9.intersection_lt_of_square" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceMixedOriginalIntersectionProperR9.Linear.intersection_lt
#check @Feit.SourceMixedOriginalIntersectionProperR9.Unitary.intersection_lt
#check @Feit.SourceMixedOriginalIntersectionProperR9.Linear.overFiniteLimits
#check @Feit.SourceMixedOriginalIntersectionProperR9.Linear.groupFiniteLimits
#check @Feit.SourceMixedOriginalIntersectionProperR9.Linear.torusFintype
#check @Feit.SourceMixedOriginalIntersectionProperR9.Linear.specialNormal
#check @Feit.SourceMixedOriginalIntersectionProperR9.Unitary.overFiniteLimits
#check @Feit.SourceMixedOriginalIntersectionProperR9.Unitary.groupFiniteLimits
#check @Feit.SourceMixedOriginalIntersectionProperR9.Unitary.torusFintype
#check @Feit.SourceMixedOriginalIntersectionProperR9.Unitary.finiteSpecial
#check @Feit.SourceMixedOriginalIntersectionProperR9.Unitary.specialNormal
