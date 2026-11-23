import Feit.AxiomGate
import Feit.TypeAOldTorusResidualR10

noncomputable section

feit_assert_module_axioms Feit.TypeAOldTorusResidualR10
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusResidualR10 `Feit.TypeAOldTorusResidualR10.exists_unit_ne_one
  unless declaration.toString == "_private.Feit.TypeAOldTorusResidualR10.0.Feit.TypeAOldTorusResidualR10.exists_unit_ne_one" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusResidualR10.exists_diagonal_of_commutes
feit_report_type Feit.TypeAOldTorusResidualR10.exists_diagonal_of_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusResidualR10.exists_monomial_of_diagonal_action
feit_report_type Feit.TypeAOldTorusResidualR10.exists_monomial_of_diagonal_action
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusResidualR10 `Feit.TypeAOldTorusResidualR10.ambient_matrixAction
  unless declaration.toString == "_private.Feit.TypeAOldTorusResidualR10.0.Feit.TypeAOldTorusResidualR10.ambient_matrixAction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusResidualR10 `Feit.TypeAOldTorusResidualR10.matrixAction_diagonal
  unless declaration.toString == "_private.Feit.TypeAOldTorusResidualR10.0.Feit.TypeAOldTorusResidualR10.matrixAction_diagonal" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusResidualR10.residual_of_torus_equation
feit_report_type Feit.TypeAOldTorusResidualR10.residual_of_torus_equation
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusResidualR10 `Feit.TypeAOldTorusResidualR10.diagonalFrobenius_unitAction
  unless declaration.toString == "_private.Feit.TypeAOldTorusResidualR10.0.Feit.TypeAOldTorusResidualR10.diagonalFrobenius_unitAction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusResidualR10.primal_residual
feit_report_type Feit.TypeAOldTorusResidualR10.primal_residual
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusResidualR10.dual_residual
feit_report_type Feit.TypeAOldTorusResidualR10.dual_residual
