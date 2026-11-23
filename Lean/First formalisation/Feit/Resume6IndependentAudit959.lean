import Feit.AxiomGate
import Feit.TypeAOrderedTorusReturnR10

noncomputable section

feit_assert_module_axioms Feit.TypeAOrderedTorusReturnR10
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOrderedTorusReturnR10.primal_mem_iff
feit_report_type Feit.TypeAOrderedTorusReturnR10.primal_mem_iff
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOrderedTorusReturnR10.dual_mem_iff
feit_report_type Feit.TypeAOrderedTorusReturnR10.dual_mem_iff
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOrderedTorusReturnR10.primalTorusEquiv_value
feit_report_type Feit.TypeAOrderedTorusReturnR10.primalTorusEquiv_value
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOrderedTorusReturnR10.dualTorusEquiv_value
feit_report_type Feit.TypeAOrderedTorusReturnR10.dualTorusEquiv_value
feit_report_type Feit.TypeAOrderedTorusReturnR10.primalTorus
feit_report_type Feit.TypeAOrderedTorusReturnR10.dualTorus
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOrderedTorusReturnR10 `Feit.TypeAOrderedTorusReturnR10.restrictEquiv
  unless declaration.toString == "_private.Feit.TypeAOrderedTorusReturnR10.0.Feit.TypeAOrderedTorusReturnR10.restrictEquiv" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_report_type Feit.TypeAOrderedTorusReturnR10.primalTorusEquiv
feit_report_type Feit.TypeAOrderedTorusReturnR10.dualTorusEquiv
