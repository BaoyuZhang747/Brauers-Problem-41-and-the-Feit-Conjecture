import Feit.AxiomGate
import Feit.SourceUnitaryMixedResidualR9

noncomputable section

feit_assert_module_axioms Feit.SourceUnitaryMixedResidualR9
feit_assert_no_direct_conclusion_hypothesis Feit.SourceUnitaryMixedResidualR9.mixed_residual
feit_report_type Feit.SourceUnitaryMixedResidualR9.mixed_residual
feit_assert_no_direct_conclusion_hypothesis Feit.SourceUnitaryMixedResidualR9.permutation_fibers
feit_report_type Feit.SourceUnitaryMixedResidualR9.permutation_fibers
feit_assert_no_direct_conclusion_hypothesis Feit.SourceUnitaryMixedResidualR9.residual_mem
feit_report_type Feit.SourceUnitaryMixedResidualR9.residual_mem
feit_assert_no_direct_conclusion_hypothesis Feit.SourceUnitaryMixedResidualR9.residual_of_eq
feit_report_type Feit.SourceUnitaryMixedResidualR9.residual_of_eq
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceUnitaryMixedResidualR9 `Feit.SourceUnitaryMixedResidualR9.field_left_power
  unless declaration.toString == "_private.Feit.SourceUnitaryMixedResidualR9.0.Feit.SourceUnitaryMixedResidualR9.field_left_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceUnitaryMixedResidualR9 `Feit.SourceUnitaryMixedResidualR9.graph_embedding
  unless declaration.toString == "_private.Feit.SourceUnitaryMixedResidualR9.0.Feit.SourceUnitaryMixedResidualR9.graph_embedding" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceUnitaryMixedResidualR9 `Feit.SourceUnitaryMixedResidualR9.mixed_left
  unless declaration.toString == "_private.Feit.SourceUnitaryMixedResidualR9.0.Feit.SourceUnitaryMixedResidualR9.mixed_left" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_report_type Feit.SourceUnitaryMixedResidualR9.permutation
feit_report_type Feit.SourceUnitaryMixedResidualR9.residual
feit_report_type Feit.SourceUnitaryMixedResidualR9.torusFintype
