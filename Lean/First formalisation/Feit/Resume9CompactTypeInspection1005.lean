import Feit.SpecialLinearConjugateLangProjectionR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.SpecialLinearConjugateLangProjectionR10.schemeIso_quotient
#check @Feit.SpecialLinearConjugateLangProjectionR10.schemeIso_orbit
#check @Feit.SpecialLinearConjugateLangProjectionR10.schemeComparison
#check @Feit.SpecialLinearConjugateLangProjectionR10.schemeIso
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SpecialLinearConjugateLangProjectionR10 `Feit.SpecialLinearConjugateLangProjectionR10.inferredProposition
  unless declaration.toString == "_private.Feit.SpecialLinearConjugateLangProjectionR10.0.Feit.SpecialLinearConjugateLangProjectionR10.inferredProposition" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
