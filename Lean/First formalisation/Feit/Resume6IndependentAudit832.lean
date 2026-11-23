import Feit.AxiomGate
import Feit.VaryingSkewLangReductionR8

noncomputable section

feit_assert_module_axioms Feit.VaryingSkewLangReductionR8
feit_assert_no_direct_conclusion_hypothesis Feit.VaryingSkewLangReductionR8.original_square
feit_report_type Feit.VaryingSkewLangReductionR8.original_square
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.source_object_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.source_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.target_object_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.target_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.action_hom_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.action_hom_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.reduction_hom_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.reduction_hom_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.original_action_hom_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.original_action_hom_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.raw_equivariance
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.raw_equivariance" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.transfer_square_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.transfer_square_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.VaryingSkewLangReductionR8.reduction_equivariant
feit_report_type Feit.VaryingSkewLangReductionR8.reduction_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.VaryingSkewLangReductionR8.reduction_zero
feit_report_type Feit.VaryingSkewLangReductionR8.reduction_zero
feit_report_type Feit.VaryingSkewLangReductionR8.overFiniteLimits
feit_report_type Feit.VaryingSkewLangReductionR8.groupFiniteLimits
feit_report_type Feit.VaryingSkewLangReductionR8.radicalQuotient
feit_report_type Feit.VaryingSkewLangReductionR8.headQuotient
feit_report_type Feit.VaryingSkewLangReductionR8.intersectionProductQuotient
feit_report_type Feit.VaryingSkewLangReductionR8.originalStep
feit_report_type Feit.VaryingSkewLangReductionR8.originalLocus
feit_report_type Feit.VaryingSkewLangReductionR8.reductionIso
feit_report_type Feit.VaryingSkewLangReductionR8.originalAction
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.isoSource
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.isoSource" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.isoTarget
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.isoTarget" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
