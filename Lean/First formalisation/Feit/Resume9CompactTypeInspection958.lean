import Feit.TypeAOldTorusCyclicChartsR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.diagonalAction_power
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.diagonalAction_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.forward_polynomial
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.forward_polynomial" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.backward_polynomial
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.backward_polynomial" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.forward_eq_power
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.forward_eq_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.backward_eq_power
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.backward_eq_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOldTorusCyclicChartsR10.primalFrame_zero
#check @Feit.TypeAOldTorusCyclicChartsR10.dualFrame_zero
#check @Feit.TypeAOldTorusCyclicChartsR10.primalFrame_lower
#check @Feit.TypeAOldTorusCyclicChartsR10.dualFrame_lower
#check @Feit.TypeAOldTorusCyclicChartsR10.primal_arrow
#check @Feit.TypeAOldTorusCyclicChartsR10.dual_arrow
#check @Feit.TypeAOldTorusCyclicChartsR10.graphFamily
#check @Feit.TypeAOldTorusCyclicChartsR10.rawPermutation
#check @Feit.TypeAOldTorusCyclicChartsR10.torusPermutation
#check @Feit.TypeAOldTorusCyclicChartsR10.primalFrame
#check @Feit.TypeAOldTorusCyclicChartsR10.dualFrame
