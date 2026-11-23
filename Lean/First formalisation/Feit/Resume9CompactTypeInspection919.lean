import Feit.TypeAMatrixWordReturnR9

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.TypeAMatrixWordReturnR9.dual_return
#check @Feit.TypeAMatrixWordReturnR9.graph_power_succ
#check @Feit.TypeAMatrixWordReturnR9.matrixWord_comp
#check @Feit.TypeAMatrixWordReturnR9.matrixWord_iterate
#check @Feit.TypeAMatrixWordReturnR9.matrixWord_zero
#check @Feit.TypeAMatrixWordReturnR9.primal_return
#check @Feit.TypeAMatrixWordReturnR9.wrap_graph_total
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAMatrixWordReturnR9 `Feit.TypeAMatrixWordReturnR9.graphSign_injective
  unless declaration.toString == "_private.Feit.TypeAMatrixWordReturnR9.0.Feit.TypeAMatrixWordReturnR9.graphSign_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
