import Feit.TypeAOldTorusAllAlgebraR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusAllAlgebraR10 `Feit.TypeAOldTorusAllAlgebraR10.chart_of_residual
  unless declaration.toString == "_private.Feit.TypeAOldTorusAllAlgebraR10.0.Feit.TypeAOldTorusAllAlgebraR10.chart_of_residual" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOldTorusAllAlgebraR10.primal_chart
#check @Feit.TypeAOldTorusAllAlgebraR10.dual_chart
#check @Feit.TypeAOldTorusAllAlgebraR10.primal_polynomial_chart
#check @Feit.TypeAOldTorusAllAlgebraR10.dual_polynomial_chart
