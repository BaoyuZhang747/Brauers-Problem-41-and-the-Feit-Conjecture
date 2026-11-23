import Feit.AxiomGate
import Feit.TypeAOldTorusClosingResidualR10

noncomputable section

feit_assert_module_axioms Feit.TypeAOldTorusClosingResidualR10
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusClosingResidualR10 `Feit.TypeAOldTorusClosingResidualR10.full_residual
  unless declaration.toString == "_private.Feit.TypeAOldTorusClosingResidualR10.0.Feit.TypeAOldTorusClosingResidualR10.full_residual" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusClosingResidualR10 `Feit.TypeAOldTorusClosingResidualR10.monomial_right
  unless declaration.toString == "_private.Feit.TypeAOldTorusClosingResidualR10.0.Feit.TypeAOldTorusClosingResidualR10.monomial_right" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusClosingResidualR10.primal_return
feit_report_type Feit.TypeAOldTorusClosingResidualR10.primal_return
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusClosingResidualR10.dual_return
feit_report_type Feit.TypeAOldTorusClosingResidualR10.dual_return
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusClosingResidualR10.primal_closing_residual
feit_report_type Feit.TypeAOldTorusClosingResidualR10.primal_closing_residual
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusClosingResidualR10.dual_closing_residual
feit_report_type Feit.TypeAOldTorusClosingResidualR10.dual_closing_residual
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusClosingResidualR10.primal_closing_label
feit_report_type Feit.TypeAOldTorusClosingResidualR10.primal_closing_label
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusClosingResidualR10.dual_closing_label
feit_report_type Feit.TypeAOldTorusClosingResidualR10.dual_closing_label
