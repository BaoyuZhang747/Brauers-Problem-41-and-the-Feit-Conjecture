import Feit.SourceUnitaryMixedResidualR9

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.SourceUnitaryMixedResidualR9.mixed_residual
#check @Feit.SourceUnitaryMixedResidualR9.permutation_fibers
#check @Feit.SourceUnitaryMixedResidualR9.residual_mem
#check @Feit.SourceUnitaryMixedResidualR9.residual_of_eq
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceUnitaryMixedResidualR9 `Feit.SourceUnitaryMixedResidualR9.field_left_power
  unless declaration.toString == "_private.Feit.SourceUnitaryMixedResidualR9.0.Feit.SourceUnitaryMixedResidualR9.field_left_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceUnitaryMixedResidualR9 `Feit.SourceUnitaryMixedResidualR9.graph_embedding
  unless declaration.toString == "_private.Feit.SourceUnitaryMixedResidualR9.0.Feit.SourceUnitaryMixedResidualR9.graph_embedding" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceUnitaryMixedResidualR9 `Feit.SourceUnitaryMixedResidualR9.mixed_left
  unless declaration.toString == "_private.Feit.SourceUnitaryMixedResidualR9.0.Feit.SourceUnitaryMixedResidualR9.mixed_left" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceUnitaryMixedResidualR9.permutation
#check @Feit.SourceUnitaryMixedResidualR9.residual
#check @Feit.SourceUnitaryMixedResidualR9.torusFintype
