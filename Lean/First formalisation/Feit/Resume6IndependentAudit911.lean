import Feit.AxiomGate
import Feit.TypeAOldTorusAllAlgebraR10

noncomputable section

feit_assert_module_axioms Feit.TypeAOldTorusAllAlgebraR10
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusAllAlgebraR10 `Feit.TypeAOldTorusAllAlgebraR10.chart_of_residual
  unless declaration.toString == "_private.Feit.TypeAOldTorusAllAlgebraR10.0.Feit.TypeAOldTorusAllAlgebraR10.chart_of_residual" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusAllAlgebraR10.primal_chart
feit_report_type Feit.TypeAOldTorusAllAlgebraR10.primal_chart
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusAllAlgebraR10.dual_chart
feit_report_type Feit.TypeAOldTorusAllAlgebraR10.dual_chart
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusAllAlgebraR10.primal_polynomial_chart
feit_report_type Feit.TypeAOldTorusAllAlgebraR10.primal_polynomial_chart
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusAllAlgebraR10.dual_polynomial_chart
feit_report_type Feit.TypeAOldTorusAllAlgebraR10.dual_polynomial_chart
