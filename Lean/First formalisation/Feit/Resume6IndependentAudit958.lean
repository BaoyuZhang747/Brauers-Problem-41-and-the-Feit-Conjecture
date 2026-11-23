import Feit.AxiomGate
import Feit.TypeAOldTorusCyclicChartsR10

noncomputable section

feit_assert_module_axioms Feit.TypeAOldTorusCyclicChartsR10
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.diagonalAction_power
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.diagonalAction_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.forward_polynomial
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.forward_polynomial" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.backward_polynomial
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.backward_polynomial" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.forward_eq_power
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.forward_eq_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusCyclicChartsR10 `Feit.TypeAOldTorusCyclicChartsR10.backward_eq_power
  unless declaration.toString == "_private.Feit.TypeAOldTorusCyclicChartsR10.0.Feit.TypeAOldTorusCyclicChartsR10.backward_eq_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusCyclicChartsR10.primalFrame_zero
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.primalFrame_zero
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusCyclicChartsR10.dualFrame_zero
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.dualFrame_zero
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusCyclicChartsR10.primalFrame_lower
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.primalFrame_lower
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusCyclicChartsR10.dualFrame_lower
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.dualFrame_lower
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusCyclicChartsR10.primal_arrow
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.primal_arrow
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusCyclicChartsR10.dual_arrow
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.dual_arrow
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.graphFamily
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.rawPermutation
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.torusPermutation
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.primalFrame
feit_report_type Feit.TypeAOldTorusCyclicChartsR10.dualFrame
