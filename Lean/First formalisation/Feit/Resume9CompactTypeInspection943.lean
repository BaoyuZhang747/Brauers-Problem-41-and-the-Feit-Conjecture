import Feit.TypeAOldTorusClosingResidualR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusClosingResidualR10 `Feit.TypeAOldTorusClosingResidualR10.full_residual
  unless declaration.toString == "_private.Feit.TypeAOldTorusClosingResidualR10.0.Feit.TypeAOldTorusClosingResidualR10.full_residual" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusClosingResidualR10 `Feit.TypeAOldTorusClosingResidualR10.monomial_right
  unless declaration.toString == "_private.Feit.TypeAOldTorusClosingResidualR10.0.Feit.TypeAOldTorusClosingResidualR10.monomial_right" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOldTorusClosingResidualR10.primal_return
#check @Feit.TypeAOldTorusClosingResidualR10.dual_return
#check @Feit.TypeAOldTorusClosingResidualR10.primal_closing_residual
#check @Feit.TypeAOldTorusClosingResidualR10.dual_closing_residual
#check @Feit.TypeAOldTorusClosingResidualR10.primal_closing_label
#check @Feit.TypeAOldTorusClosingResidualR10.dual_closing_label
