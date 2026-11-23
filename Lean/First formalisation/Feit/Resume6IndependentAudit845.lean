import Feit.AxiomGate
import Feit.SourceMixedVaryingReductionR8

noncomputable section

feit_assert_module_axioms Feit.SourceMixedVaryingReductionR8
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.transfer_square_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.transfer_square_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.source_object_eq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.source_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.target_object_eq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.target_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.source_action_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.source_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.reduction_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.reduction_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.target_action_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.target_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.native_equivariance
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.native_equivariance" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingReductionR8.Linear.reduction_equivariant
feit_report_type Feit.SourceMixedVaryingReductionR8.Linear.reduction_equivariant
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.source_object_eq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.source_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.target_object_eq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.target_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.source_action_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.source_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.reduction_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.reduction_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.target_action_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.target_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.native_equivariance
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.native_equivariance" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingReductionR8.Unitary.reduction_equivariant
feit_report_type Feit.SourceMixedVaryingReductionR8.Unitary.reduction_equivariant
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.isoSource
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.isoSource" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.isoTarget
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.isoTarget" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_report_type Feit.SourceMixedVaryingReductionR8.Linear.torusFintype
feit_report_type Feit.SourceMixedVaryingReductionR8.Linear.overFiniteLimits
feit_report_type Feit.SourceMixedVaryingReductionR8.Linear.groupFiniteLimits
feit_report_type Feit.SourceMixedVaryingReductionR8.Linear.originalLocus
feit_report_type Feit.SourceMixedVaryingReductionR8.Linear.originalAction
feit_report_type Feit.SourceMixedVaryingReductionR8.Linear.reductionIso
feit_report_type Feit.SourceMixedVaryingReductionR8.Unitary.torusFintype
feit_report_type Feit.SourceMixedVaryingReductionR8.Unitary.overFiniteLimits
feit_report_type Feit.SourceMixedVaryingReductionR8.Unitary.groupFiniteLimits
feit_report_type Feit.SourceMixedVaryingReductionR8.Unitary.originalLocus
feit_report_type Feit.SourceMixedVaryingReductionR8.Unitary.originalAction
feit_report_type Feit.SourceMixedVaryingReductionR8.Unitary.reductionIso
