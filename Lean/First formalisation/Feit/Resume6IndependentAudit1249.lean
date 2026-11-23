import Feit.AxiomGate
import Feit.TypeA4LongestWordUnitR13

noncomputable section

feit_assert_module_axioms Feit.TypeA4LongestWordUnitR13
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordUnitR13.deltaUnit_conjugates_simple
feit_report_type Feit.TypeA4LongestWordUnitR13.deltaUnit_conjugates_simple
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordUnitR13.deltaUnit_val
feit_report_type Feit.TypeA4LongestWordUnitR13.deltaUnit_val
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordUnitR13.map_delta_of_generators
feit_report_type Feit.TypeA4LongestWordUnitR13.map_delta_of_generators
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA4LongestWordUnitR13.simpleUnit_val
feit_report_type Feit.TypeA4LongestWordUnitR13.simpleUnit_val
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordUnitR13 `Feit.TypeA4LongestWordUnitR13.quadratic_left
  unless declaration.toString == "_private.Feit.TypeA4LongestWordUnitR13.0.Feit.TypeA4LongestWordUnitR13.quadratic_left" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordUnitR13 `Feit.TypeA4LongestWordUnitR13.quadratic_right
  unless declaration.toString == "_private.Feit.TypeA4LongestWordUnitR13.0.Feit.TypeA4LongestWordUnitR13.quadratic_right" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_report_type Feit.TypeA4LongestWordUnitR13.simpleUnit
feit_report_type Feit.TypeA4LongestWordUnitR13.deltaUnit
