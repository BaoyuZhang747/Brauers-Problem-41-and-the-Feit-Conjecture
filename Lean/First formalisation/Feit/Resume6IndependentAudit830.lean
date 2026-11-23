import Feit.AxiomGate
import Feit.SourceMixedOriginalCommonCoverR9

noncomputable section

feit_assert_module_axioms Feit.SourceMixedOriginalCommonCoverR9
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedOriginalCommonCoverR9 `Feit.SourceMixedOriginalCommonCoverR9.invariant_transport
  unless declaration.toString == "_private.Feit.SourceMixedOriginalCommonCoverR9.0.Feit.SourceMixedOriginalCommonCoverR9.invariant_transport" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedOriginalCommonCoverR9 `Feit.SourceMixedOriginalCommonCoverR9.lower_invariant_transport
  unless declaration.toString == "_private.Feit.SourceMixedOriginalCommonCoverR9.0.Feit.SourceMixedOriginalCommonCoverR9.lower_invariant_transport" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedOriginalCommonCoverR9.Linear.original_finite_common_cover
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Linear.original_finite_common_cover
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedOriginalCommonCoverR9.Unitary.original_finite_common_cover
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Unitary.original_finite_common_cover
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Linear.overFiniteLimits
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Linear.groupFiniteLimits
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Linear.torusFintype
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Linear.specialNormal
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Unitary.overFiniteLimits
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Unitary.groupFiniteLimits
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Unitary.torusFintype
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Unitary.finiteSpecial
feit_report_type Feit.SourceMixedOriginalCommonCoverR9.Unitary.specialNormal
