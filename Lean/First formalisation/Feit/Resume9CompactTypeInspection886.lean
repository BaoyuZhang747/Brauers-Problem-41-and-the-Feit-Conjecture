import Feit.TypeAOriginalLeviProductSquareR9

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOriginalLeviProductSquareR9 `Feit.TypeAOriginalLeviProductSquareR9.forward_equation
  unless declaration.toString == "_private.Feit.TypeAOriginalLeviProductSquareR9.0.Feit.TypeAOriginalLeviProductSquareR9.forward_equation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOriginalLeviProductSquareR9.component_scheme_square
#check @Feit.TypeAOriginalLeviProductSquareR9.componentLower_square
#check @Feit.TypeAOriginalLeviProductSquareR9.componentLower_point
#check @Feit.TypeAOriginalLeviProductSquareR9.product_all_algebra_square
#check @Feit.TypeAOriginalLeviProductSquareR9.chart_conjugation
#check @Feit.TypeAOriginalLeviProductSquareR9.product_scheme_square
#check @Feit.TypeAOriginalLeviProductSquareR9.product_lower_square
#check @Feit.TypeAOriginalLeviProductSquareR9.componentLower
#check @Feit.TypeAOriginalLeviProductSquareR9.matrixProduct
