import Feit.SourceReferenceTorusFullFChartR9

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceReferenceTorusFullFChartR9 `Feit.SourceReferenceTorusFullFChartR9.full_frame_of_equation
  unless declaration.toString == "_private.Feit.SourceReferenceTorusFullFChartR9.0.Feit.SourceReferenceTorusFullFChartR9.full_frame_of_equation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceReferenceTorusFullFChartR9 `Feit.SourceReferenceTorusFullFChartR9.full_chart_of_equation
  unless declaration.toString == "_private.Feit.SourceReferenceTorusFullFChartR9.0.Feit.SourceReferenceTorusFullFChartR9.full_chart_of_equation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceReferenceTorusFullFChartR9.Linear.fullF_frame
#check @Feit.SourceReferenceTorusFullFChartR9.Linear.fullF_chart
#check @Feit.SourceReferenceTorusFullFChartR9.Unitary.fullF_frame
#check @Feit.SourceReferenceTorusFullFChartR9.Unitary.fullF_chart
#check @Feit.SourceReferenceTorusFullFChartR9.Linear.torusFintype
#check @Feit.SourceReferenceTorusFullFChartR9.Unitary.torusFintype
