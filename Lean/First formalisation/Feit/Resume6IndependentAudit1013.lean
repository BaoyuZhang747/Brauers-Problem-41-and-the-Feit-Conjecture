import Feit.AxiomGate
import Feit.TypeAOldTorusRoundtripR10

noncomputable section

feit_assert_module_axioms Feit.TypeAOldTorusRoundtripR10
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusRoundtripR10 `Feit.TypeAOldTorusRoundtripR10.prefix_internal
  unless declaration.toString == "_private.Feit.TypeAOldTorusRoundtripR10.0.Feit.TypeAOldTorusRoundtripR10.prefix_internal" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusRoundtripR10.permutationPrefix_closing
feit_report_type Feit.TypeAOldTorusRoundtripR10.permutationPrefix_closing
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOldTorusRoundtripR10 `Feit.TypeAOldTorusRoundtripR10.pair_ext
  unless declaration.toString == "_private.Feit.TypeAOldTorusRoundtripR10.0.Feit.TypeAOldTorusRoundtripR10.pair_ext" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusRoundtripR10.monodromy_liftedPair
feit_report_type Feit.TypeAOldTorusRoundtripR10.monodromy_liftedPair
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOldTorusRoundtripR10.zeroPair_liftedPair
feit_report_type Feit.TypeAOldTorusRoundtripR10.zeroPair_liftedPair
