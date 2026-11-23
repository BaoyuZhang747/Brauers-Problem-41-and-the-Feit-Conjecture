import Feit.AxiomGate
import Feit.TypeA4LongestWordR13

noncomputable section

feit_assert_module_axioms Feit.TypeA4LongestWordR13
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordR13.delta_mul_simple
feit_report_type Feit.TypeA4LongestWordR13.delta_mul_simple
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordR13.delta_sq_central
feit_report_type Feit.TypeA4LongestWordR13.delta_sq_central
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordR13.delta_sq_mul_simple
feit_report_type Feit.TypeA4LongestWordR13.delta_sq_mul_simple
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordR13.opposition_word
feit_report_type Feit.TypeA4LongestWordR13.opposition_word
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordR13 `Feit.TypeA4LongestWordR13.braid_step
  unless declaration.toString == "_private.Feit.TypeA4LongestWordR13.0.Feit.TypeA4LongestWordR13.braid_step" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordR13 `Feit.TypeA4LongestWordR13.in_context
  unless declaration.toString == "_private.Feit.TypeA4LongestWordR13.0.Feit.TypeA4LongestWordR13.in_context" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordR13 `Feit.TypeA4LongestWordR13.swap_step
  unless declaration.toString == "_private.Feit.TypeA4LongestWordR13.0.Feit.TypeA4LongestWordR13.swap_step" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordR13 `Feit.TypeA4LongestWordR13.word_append
  unless declaration.toString == "_private.Feit.TypeA4LongestWordR13.0.Feit.TypeA4LongestWordR13.word_append" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_report_type Feit.TypeA4LongestWordR13.simple
feit_report_type Feit.TypeA4LongestWordR13.longestWord
feit_report_type Feit.TypeA4LongestWordR13.delta
