import Feit.AxiomGate
import Feit.ProjectiveCocharacterCentralizerR11

noncomputable section

feit_assert_module_axioms Feit.ProjectiveCocharacterCentralizerR11
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProjectiveCocharacterCentralizerR11 `Feit.ProjectiveCocharacterCentralizerR11.scalar_defect_power
  unless declaration.toString == "_private.Feit.ProjectiveCocharacterCentralizerR11.0.Feit.ProjectiveCocharacterCentralizerR11.scalar_defect_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.ProjectiveCocharacterCentralizerR11.commutes_of_projective
feit_report_type Feit.ProjectiveCocharacterCentralizerR11.commutes_of_projective
feit_assert_no_direct_conclusion_hypothesis Feit.ProjectiveCocharacterCentralizerR11.mem_weightCentralizer_iff
feit_report_type Feit.ProjectiveCocharacterCentralizerR11.mem_weightCentralizer_iff
feit_assert_no_direct_conclusion_hypothesis Feit.ProjectiveCocharacterCentralizerR11.mem_projective_weightCentralizer_iff
feit_report_type Feit.ProjectiveCocharacterCentralizerR11.mem_projective_weightCentralizer_iff
