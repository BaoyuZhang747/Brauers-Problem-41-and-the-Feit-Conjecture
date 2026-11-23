import Feit.ProjectiveCocharacterCentralizerR11

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProjectiveCocharacterCentralizerR11 `Feit.ProjectiveCocharacterCentralizerR11.scalar_defect_power
  unless declaration.toString == "_private.Feit.ProjectiveCocharacterCentralizerR11.0.Feit.ProjectiveCocharacterCentralizerR11.scalar_defect_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.ProjectiveCocharacterCentralizerR11.commutes_of_projective
#check @Feit.ProjectiveCocharacterCentralizerR11.mem_weightCentralizer_iff
#check @Feit.ProjectiveCocharacterCentralizerR11.mem_projective_weightCentralizer_iff
