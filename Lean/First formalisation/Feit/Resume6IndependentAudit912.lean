import Feit.AxiomGate
import Feit.VaryingSkewLangCompactSupportR9

noncomputable section

feit_assert_module_axioms Feit.VaryingSkewLangCompactSupportR9
feit_assert_no_direct_conclusion_hypothesis Feit.VaryingSkewLangCompactSupportR9.reduction_conjugates
feit_report_type Feit.VaryingSkewLangCompactSupportR9.reduction_conjugates
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transfer_square_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transfer_square_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.conjugates_of_square
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.conjugates_of_square" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometry_source_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometry_source_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometry_target_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometry_target_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometry_reduction_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometry_reduction_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometry_source_action_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometry_source_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometry_target_action_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometry_target_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometry_square
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometry_square" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometry_conjugates
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometry_conjugates" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.sealedGeometryPair
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.sealedGeometryPair" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.source_geometry_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.source_geometry_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.target_geometry_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.target_geometry_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transported_source_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transported_source_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transported_target_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transported_target_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transported_source_action_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transported_source_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transported_target_action_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transported_target_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transported_reduction_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transported_reduction_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transported_square
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transported_square" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.sealedTraceInput
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.sealedTraceInput" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.source_trace_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.source_trace_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.target_trace_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.target_trace_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.sealed_trace
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.sealed_trace" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.input_trace
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.input_trace" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.input_result_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.input_result_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transported_eulerTrace
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transported_eulerTrace" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.source_transported_trace
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.source_transported_trace" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.target_transported_trace
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.target_transported_trace" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometry_eulerTrace
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometry_eulerTrace" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.VaryingSkewLangCompactSupportR9.eulerTrace_reduction
feit_report_type Feit.VaryingSkewLangCompactSupportR9.eulerTrace_reduction
feit_report_type Feit.VaryingSkewLangCompactSupportR9.overFiniteLimits
feit_report_type Feit.VaryingSkewLangCompactSupportR9.groupFiniteLimits
feit_report_type Feit.VaryingSkewLangCompactSupportR9.originalGeometry
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometrySourceAction
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometrySourceAction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometryTargetAction
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometryTargetAction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.geometryReduction
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.geometryReduction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.isoSource
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.isoSource" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.isoTarget
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.isoTarget" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transportedSourceAction
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transportedSourceAction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transportedTargetAction
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transportedTargetAction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.transportedReduction
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.transportedReduction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangCompactSupportR9 `Feit.VaryingSkewLangCompactSupportR9.traceInput
  unless declaration.toString == "_private.Feit.VaryingSkewLangCompactSupportR9.0.Feit.VaryingSkewLangCompactSupportR9.traceInput" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
