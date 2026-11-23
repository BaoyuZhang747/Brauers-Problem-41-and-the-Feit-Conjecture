import Feit.AxiomGate
import Feit.SourceMixedVaryingLangR8

noncomputable section

feit_assert_module_axioms Feit.SourceMixedVaryingLangR8
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingLangR8.Linear.lower_normalizes
feit_report_type Feit.SourceMixedVaryingLangR8.Linear.lower_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingLangR8.Linear.action_on_lift
feit_report_type Feit.SourceMixedVaryingLangR8.Linear.action_on_lift
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingLangR8.Unitary.lower_normalizes
feit_report_type Feit.SourceMixedVaryingLangR8.Unitary.lower_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingLangR8.Unitary.action_on_lift
feit_report_type Feit.SourceMixedVaryingLangR8.Unitary.action_on_lift
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingLangR8 `Feit.SourceMixedVaryingLangR8.Linear.special_mem_cover
  unless declaration.toString == "_private.Feit.SourceMixedVaryingLangR8.0.Feit.SourceMixedVaryingLangR8.Linear.special_mem_cover" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingLangR8 `Feit.SourceMixedVaryingLangR8.Unitary.special_mem_cover
  unless declaration.toString == "_private.Feit.SourceMixedVaryingLangR8.0.Feit.SourceMixedVaryingLangR8.Unitary.special_mem_cover" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_report_type Feit.SourceMixedVaryingLangR8.Linear.lowerRestriction
feit_report_type Feit.SourceMixedVaryingLangR8.Linear.powerSymmetry
feit_report_type Feit.SourceMixedVaryingLangR8.Linear.locus
feit_report_type Feit.SourceMixedVaryingLangR8.Linear.action
feit_report_type Feit.SourceMixedVaryingLangR8.Unitary.lowerRestriction
feit_report_type Feit.SourceMixedVaryingLangR8.Unitary.powerSymmetry
feit_report_type Feit.SourceMixedVaryingLangR8.Unitary.locus
feit_report_type Feit.SourceMixedVaryingLangR8.Unitary.action
feit_report_type Feit.SourceMixedVaryingLangR8.Linear.torusFintype
feit_report_type Feit.SourceMixedVaryingLangR8.Linear.overFiniteLimits
feit_report_type Feit.SourceMixedVaryingLangR8.Linear.groupFiniteLimits
feit_report_type Feit.SourceMixedVaryingLangR8.Unitary.torusFintype
feit_report_type Feit.SourceMixedVaryingLangR8.Unitary.overFiniteLimits
feit_report_type Feit.SourceMixedVaryingLangR8.Unitary.groupFiniteLimits
