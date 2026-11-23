import Feit.AxiomGate
import Feit.TypeATorusEvaluationProductR10

noncomputable section

feit_assert_module_axioms Feit.TypeATorusEvaluationProductR10
feit_assert_no_direct_conclusion_hypothesis Feit.TypeATorusEvaluationProductR10.coordinates_prefix
feit_report_type Feit.TypeATorusEvaluationProductR10.coordinates_prefix
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeATorusEvaluationProductR10 `Feit.TypeATorusEvaluationProductR10.product_zpow_sum
  unless declaration.toString == "_private.Feit.TypeATorusEvaluationProductR10.0.Feit.TypeATorusEvaluationProductR10.product_zpow_sum" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeATorusEvaluationProductR10.evaluation_product
feit_report_type Feit.TypeATorusEvaluationProductR10.evaluation_product
