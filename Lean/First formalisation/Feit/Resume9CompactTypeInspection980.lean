import Feit.TypeATorusEvaluationProductR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.TypeATorusEvaluationProductR10.coordinates_prefix
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeATorusEvaluationProductR10 `Feit.TypeATorusEvaluationProductR10.product_zpow_sum
  unless declaration.toString == "_private.Feit.TypeATorusEvaluationProductR10.0.Feit.TypeATorusEvaluationProductR10.product_zpow_sum" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeATorusEvaluationProductR10.evaluation_product
