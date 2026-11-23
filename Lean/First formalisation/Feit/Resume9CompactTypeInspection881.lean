import Feit.SourceReferenceTorusFullFActionR9

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceReferenceTorusFullFActionR9 `Feit.SourceReferenceTorusFullFActionR9.full_frame_of_equation
  unless declaration.toString == "_private.Feit.SourceReferenceTorusFullFActionR9.0.Feit.SourceReferenceTorusFullFActionR9.full_frame_of_equation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceReferenceTorusFullFActionR9.Linear.fullF_frame
#check @Feit.SourceReferenceTorusFullFActionR9.Unitary.fullF_frame
#check @Feit.SourceReferenceTorusFullFActionR9.Linear.torusFintype
#check @Feit.SourceReferenceTorusFullFActionR9.Unitary.torusFintype
