import Feit.AxiomGate
import Feit.SourceReferenceTorusFullFActionR9

noncomputable section

feit_assert_module_axioms Feit.SourceReferenceTorusFullFActionR9
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceReferenceTorusFullFActionR9 `Feit.SourceReferenceTorusFullFActionR9.full_frame_of_equation
  unless declaration.toString == "_private.Feit.SourceReferenceTorusFullFActionR9.0.Feit.SourceReferenceTorusFullFActionR9.full_frame_of_equation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceReferenceTorusFullFActionR9.Linear.fullF_frame
feit_report_type Feit.SourceReferenceTorusFullFActionR9.Linear.fullF_frame
feit_assert_no_direct_conclusion_hypothesis Feit.SourceReferenceTorusFullFActionR9.Unitary.fullF_frame
feit_report_type Feit.SourceReferenceTorusFullFActionR9.Unitary.fullF_frame
feit_report_type Feit.SourceReferenceTorusFullFActionR9.Linear.torusFintype
feit_report_type Feit.SourceReferenceTorusFullFActionR9.Unitary.torusFintype
