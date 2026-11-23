import Feit.TypeAOldTorusResidualR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusResidualR10 `Feit.TypeAOldTorusResidualR10.exists_unit_ne_one
  unless declaration.toString == "_private.Feit.TypeAOldTorusResidualR10.0.Feit.TypeAOldTorusResidualR10.exists_unit_ne_one" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOldTorusResidualR10.exists_diagonal_of_commutes
#check @Feit.TypeAOldTorusResidualR10.exists_monomial_of_diagonal_action
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusResidualR10 `Feit.TypeAOldTorusResidualR10.ambient_matrixAction
  unless declaration.toString == "_private.Feit.TypeAOldTorusResidualR10.0.Feit.TypeAOldTorusResidualR10.ambient_matrixAction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusResidualR10 `Feit.TypeAOldTorusResidualR10.matrixAction_diagonal
  unless declaration.toString == "_private.Feit.TypeAOldTorusResidualR10.0.Feit.TypeAOldTorusResidualR10.matrixAction_diagonal" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOldTorusResidualR10.residual_of_torus_equation
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusResidualR10 `Feit.TypeAOldTorusResidualR10.diagonalFrobenius_unitAction
  unless declaration.toString == "_private.Feit.TypeAOldTorusResidualR10.0.Feit.TypeAOldTorusResidualR10.diagonalFrobenius_unitAction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOldTorusResidualR10.primal_residual
#check @Feit.TypeAOldTorusResidualR10.dual_residual
