import Feit.TypeAOldTorusFramesR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.TypeAOldTorusFramesR10.forward_zero
#check @Feit.TypeAOldTorusFramesR10.backward_zero
#check @Feit.TypeAOldTorusFramesR10.forward_step
#check @Feit.TypeAOldTorusFramesR10.backward_step
#check @Feit.TypeAOldTorusFramesR10.forward_mem
#check @Feit.TypeAOldTorusFramesR10.backward_mem
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusFramesR10 `Feit.TypeAOldTorusFramesR10.image_chart
  unless declaration.toString == "_private.Feit.TypeAOldTorusFramesR10.0.Feit.TypeAOldTorusFramesR10.image_chart" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOldTorusFramesR10.forward_chart
#check @Feit.TypeAOldTorusFramesR10.backward_chart
#check @Feit.TypeAOldTorusFramesR10.primal_wrap_permutation
#check @Feit.TypeAOldTorusFramesR10.dual_wrap_permutation
#check @Feit.TypeAOldTorusFramesR10.forward
#check @Feit.TypeAOldTorusFramesR10.backward
