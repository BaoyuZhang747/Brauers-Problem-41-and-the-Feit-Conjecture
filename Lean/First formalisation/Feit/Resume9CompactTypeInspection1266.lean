import Feit.QuadraticMatrixDeterminantR13

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.QuadraticMatrixDeterminantR13 `Feit.QuadraticMatrixDeterminantR13.prod_of_two_values
  unless declaration.toString == "_private.Feit.QuadraticMatrixDeterminantR13.0.Feit.QuadraticMatrixDeterminantR13.prod_of_two_values" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.QuadraticMatrixDeterminantR13.root_eq_or_eq_neg_one
#check @Feit.QuadraticMatrixDeterminantR13.det_eq_of_quadratic
#check @Feit.QuadraticMatrixDeterminantR13.rational_det_eq_of_quadratic
