import Feit.AxiomGate
import Feit.TypeAOrderedDualCentralizerR10

noncomputable section

feit_assert_module_axioms Feit.TypeAOrderedDualCentralizerR10
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOrderedDualCentralizerR10 `Feit.TypeAOrderedDualCentralizerR10.inverse_power_centralizer
  unless declaration.toString == "_private.Feit.TypeAOrderedDualCentralizerR10.0.Feit.TypeAOrderedDualCentralizerR10.inverse_power_centralizer" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOrderedDualCentralizerR10.full_product_centralizer
feit_report_type Feit.TypeAOrderedDualCentralizerR10.full_product_centralizer
