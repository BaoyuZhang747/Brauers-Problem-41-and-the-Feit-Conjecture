import Feit.TypeAOldTorusRoundtripR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusRoundtripR10 `Feit.TypeAOldTorusRoundtripR10.prefix_internal
  unless declaration.toString == "_private.Feit.TypeAOldTorusRoundtripR10.0.Feit.TypeAOldTorusRoundtripR10.prefix_internal" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOldTorusRoundtripR10.permutationPrefix_closing
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusRoundtripR10 `Feit.TypeAOldTorusRoundtripR10.pair_ext
  unless declaration.toString == "_private.Feit.TypeAOldTorusRoundtripR10.0.Feit.TypeAOldTorusRoundtripR10.pair_ext" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOldTorusRoundtripR10.monodromy_liftedPair
#check @Feit.TypeAOldTorusRoundtripR10.zeroPair_liftedPair
