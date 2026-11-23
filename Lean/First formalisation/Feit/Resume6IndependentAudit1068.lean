import Feit.AxiomGate
import Feit.RationalS3ExtensionR11

noncomputable section

feit_assert_module_axioms Feit.RationalS3ExtensionR11
feit_assert_no_direct_conclusion_hypothesis Feit.RationalS3ExtensionR11.bottomCharacter_apply
feit_report_type Feit.RationalS3ExtensionR11.bottomCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.RationalS3ExtensionR11.bottomCharacter_field
feit_report_type Feit.RationalS3ExtensionR11.bottomCharacter_field
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.RationalS3ExtensionR11 `Feit.RationalS3ExtensionR11.normalEquiv_conjugation
  unless declaration.toString == "_private.Feit.RationalS3ExtensionR11.0.Feit.RationalS3ExtensionR11.normalEquiv_conjugation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.RationalS3ExtensionR11.bottomCharacter_invariant
feit_report_type Feit.RationalS3ExtensionR11.bottomCharacter_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.RationalS3ExtensionR11.local_extension
feit_report_type Feit.RationalS3ExtensionR11.local_extension
feit_assert_no_direct_conclusion_hypothesis Feit.RationalS3ExtensionR11.exists_rational_extension
feit_report_type Feit.RationalS3ExtensionR11.exists_rational_extension
feit_report_type Feit.RationalS3ExtensionR11.bottomCharacter
