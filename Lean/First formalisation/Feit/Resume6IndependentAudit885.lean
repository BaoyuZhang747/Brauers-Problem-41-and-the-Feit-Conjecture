import Feit.AxiomGate
import Feit.SourceReferenceTorusFullFChartR9

noncomputable section

feit_assert_module_axioms Feit.SourceReferenceTorusFullFChartR9
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceReferenceTorusFullFChartR9 `Feit.SourceReferenceTorusFullFChartR9.full_frame_of_equation
  unless declaration.toString == "_private.Feit.SourceReferenceTorusFullFChartR9.0.Feit.SourceReferenceTorusFullFChartR9.full_frame_of_equation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceReferenceTorusFullFChartR9 `Feit.SourceReferenceTorusFullFChartR9.full_chart_of_equation
  unless declaration.toString == "_private.Feit.SourceReferenceTorusFullFChartR9.0.Feit.SourceReferenceTorusFullFChartR9.full_chart_of_equation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceReferenceTorusFullFChartR9.Linear.fullF_frame
feit_report_type Feit.SourceReferenceTorusFullFChartR9.Linear.fullF_frame
feit_assert_no_direct_conclusion_hypothesis Feit.SourceReferenceTorusFullFChartR9.Linear.fullF_chart
feit_report_type Feit.SourceReferenceTorusFullFChartR9.Linear.fullF_chart
feit_assert_no_direct_conclusion_hypothesis Feit.SourceReferenceTorusFullFChartR9.Unitary.fullF_frame
feit_report_type Feit.SourceReferenceTorusFullFChartR9.Unitary.fullF_frame
feit_assert_no_direct_conclusion_hypothesis Feit.SourceReferenceTorusFullFChartR9.Unitary.fullF_chart
feit_report_type Feit.SourceReferenceTorusFullFChartR9.Unitary.fullF_chart
feit_report_type Feit.SourceReferenceTorusFullFChartR9.Linear.torusFintype
feit_report_type Feit.SourceReferenceTorusFullFChartR9.Unitary.torusFintype
