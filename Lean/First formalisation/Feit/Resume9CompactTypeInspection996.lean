import Feit.TypeAOrderedDualCentralizerR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOrderedDualCentralizerR10 `Feit.TypeAOrderedDualCentralizerR10.inverse_power_centralizer
  unless declaration.toString == "_private.Feit.TypeAOrderedDualCentralizerR10.0.Feit.TypeAOrderedDualCentralizerR10.inverse_power_centralizer" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOrderedDualCentralizerR10.full_product_centralizer
