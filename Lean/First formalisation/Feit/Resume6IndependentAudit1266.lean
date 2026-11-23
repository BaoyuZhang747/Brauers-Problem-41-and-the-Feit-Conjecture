import Feit.AxiomGate
import Feit.QuadraticMatrixDeterminantR13

noncomputable section

feit_assert_module_axioms Feit.QuadraticMatrixDeterminantR13
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.QuadraticMatrixDeterminantR13 `Feit.QuadraticMatrixDeterminantR13.prod_of_two_values
  unless declaration.toString == "_private.Feit.QuadraticMatrixDeterminantR13.0.Feit.QuadraticMatrixDeterminantR13.prod_of_two_values" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.QuadraticMatrixDeterminantR13.root_eq_or_eq_neg_one
feit_report_type Feit.QuadraticMatrixDeterminantR13.root_eq_or_eq_neg_one
feit_assert_no_direct_conclusion_hypothesis Feit.QuadraticMatrixDeterminantR13.det_eq_of_quadratic
feit_report_type Feit.QuadraticMatrixDeterminantR13.det_eq_of_quadratic
feit_assert_no_direct_conclusion_hypothesis Feit.QuadraticMatrixDeterminantR13.rational_det_eq_of_quadratic
feit_report_type Feit.QuadraticMatrixDeterminantR13.rational_det_eq_of_quadratic
