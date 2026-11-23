import Feit.AxiomGate
import Feit.TypeA4LongestWordAdjointR13

noncomputable section

feit_assert_module_axioms Feit.TypeA4LongestWordAdjointR13
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordAdjointR13 `Feit.TypeA4LongestWordAdjointR13.word_append
  unless declaration.toString == "_private.Feit.TypeA4LongestWordAdjointR13.0.Feit.TypeA4LongestWordAdjointR13.word_append" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordAdjointR13 `Feit.TypeA4LongestWordAdjointR13.in_context
  unless declaration.toString == "_private.Feit.TypeA4LongestWordAdjointR13.0.Feit.TypeA4LongestWordAdjointR13.in_context" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordAdjointR13 `Feit.TypeA4LongestWordAdjointR13.swap_step
  unless declaration.toString == "_private.Feit.TypeA4LongestWordAdjointR13.0.Feit.TypeA4LongestWordAdjointR13.swap_step" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordAdjointR13 `Feit.TypeA4LongestWordAdjointR13.braid_step
  unless declaration.toString == "_private.Feit.TypeA4LongestWordAdjointR13.0.Feit.TypeA4LongestWordAdjointR13.braid_step" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordAdjointR13.word_reverse
feit_report_type Feit.TypeA4LongestWordAdjointR13.word_reverse
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordAdjointR13.star_word
feit_report_type Feit.TypeA4LongestWordAdjointR13.star_word
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordAdjointR13.delta_selfAdjoint
feit_report_type Feit.TypeA4LongestWordAdjointR13.delta_selfAdjoint
