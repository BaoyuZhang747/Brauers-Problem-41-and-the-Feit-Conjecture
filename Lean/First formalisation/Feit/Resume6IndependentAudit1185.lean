import Feit.AxiomGate
import Feit.SourcePacketIncidenceFieldsR13

noncomputable section

feit_assert_module_axioms Feit.SourcePacketIncidenceFieldsR13
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourcePacketIncidenceFieldsR13 `Feit.SourcePacketIncidenceFieldsR13.image_range_eq_of_fixed
  unless declaration.toString == "_private.Feit.SourcePacketIncidenceFieldsR13.0.Feit.SourcePacketIncidenceFieldsR13.image_range_eq_of_fixed" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourcePacketIncidenceFieldsR13 `Feit.SourcePacketIncidenceFieldsR13.inflated_pairing_galois
  unless declaration.toString == "_private.Feit.SourcePacketIncidenceFieldsR13.0.Feit.SourcePacketIncidenceFieldsR13.inflated_pairing_galois" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourcePacketIncidenceFieldsR13.fixed_iff
feit_report_type Feit.SourcePacketIncidenceFieldsR13.fixed_iff
feit_assert_no_direct_conclusion_hypothesis Feit.SourcePacketIncidenceFieldsR13.field_eq
feit_report_type Feit.SourcePacketIncidenceFieldsR13.field_eq
