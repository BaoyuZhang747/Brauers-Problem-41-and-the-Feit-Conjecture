import Feit.AxiomGate
import Feit.TypeAMatrixWordReturnR9

noncomputable section

feit_assert_module_axioms Feit.TypeAMatrixWordReturnR9
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAMatrixWordReturnR9.dual_return
feit_report_type Feit.TypeAMatrixWordReturnR9.dual_return
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAMatrixWordReturnR9.graph_power_succ
feit_report_type Feit.TypeAMatrixWordReturnR9.graph_power_succ
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAMatrixWordReturnR9.matrixWord_comp
feit_report_type Feit.TypeAMatrixWordReturnR9.matrixWord_comp
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAMatrixWordReturnR9.matrixWord_iterate
feit_report_type Feit.TypeAMatrixWordReturnR9.matrixWord_iterate
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAMatrixWordReturnR9.matrixWord_zero
feit_report_type Feit.TypeAMatrixWordReturnR9.matrixWord_zero
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAMatrixWordReturnR9.primal_return
feit_report_type Feit.TypeAMatrixWordReturnR9.primal_return
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAMatrixWordReturnR9.wrap_graph_total
feit_report_type Feit.TypeAMatrixWordReturnR9.wrap_graph_total
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAMatrixWordReturnR9 `Feit.TypeAMatrixWordReturnR9.graphSign_injective
  unless declaration.toString == "_private.Feit.TypeAMatrixWordReturnR9.0.Feit.TypeAMatrixWordReturnR9.graphSign_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
