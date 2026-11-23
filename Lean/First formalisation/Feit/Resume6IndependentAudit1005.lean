import Feit.AxiomGate
import Feit.SpecialLinearConjugateLangProjectionR10

noncomputable section

feit_assert_module_axioms Feit.SpecialLinearConjugateLangProjectionR10
feit_assert_no_direct_conclusion_hypothesis Feit.SpecialLinearConjugateLangProjectionR10.schemeIso_quotient
feit_report_type Feit.SpecialLinearConjugateLangProjectionR10.schemeIso_quotient
feit_assert_no_direct_conclusion_hypothesis Feit.SpecialLinearConjugateLangProjectionR10.schemeIso_orbit
feit_report_type Feit.SpecialLinearConjugateLangProjectionR10.schemeIso_orbit
feit_report_type Feit.SpecialLinearConjugateLangProjectionR10.schemeComparison
feit_report_type Feit.SpecialLinearConjugateLangProjectionR10.schemeIso
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SpecialLinearConjugateLangProjectionR10 `Feit.SpecialLinearConjugateLangProjectionR10.inferredProposition
  unless declaration.toString == "_private.Feit.SpecialLinearConjugateLangProjectionR10.0.Feit.SpecialLinearConjugateLangProjectionR10.inferredProposition" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
