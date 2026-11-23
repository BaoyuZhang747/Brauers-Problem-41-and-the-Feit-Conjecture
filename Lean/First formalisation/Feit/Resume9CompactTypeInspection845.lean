import Feit.SourceMixedVaryingReductionR8

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.transfer_square_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.transfer_square_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.source_object_eq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.source_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.target_object_eq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.target_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.source_action_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.source_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.reduction_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.reduction_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.target_action_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.target_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Linear.native_equivariance
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Linear.native_equivariance" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceMixedVaryingReductionR8.Linear.reduction_equivariant
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.source_object_eq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.source_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.target_object_eq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.target_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.source_action_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.source_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.reduction_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.reduction_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.target_action_heq
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.target_action_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.Unitary.native_equivariance
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.Unitary.native_equivariance" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceMixedVaryingReductionR8.Unitary.reduction_equivariant
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.isoSource
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.isoSource" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedVaryingReductionR8 `Feit.SourceMixedVaryingReductionR8.isoTarget
  unless declaration.toString == "_private.Feit.SourceMixedVaryingReductionR8.0.Feit.SourceMixedVaryingReductionR8.isoTarget" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceMixedVaryingReductionR8.Linear.torusFintype
#check @Feit.SourceMixedVaryingReductionR8.Linear.overFiniteLimits
#check @Feit.SourceMixedVaryingReductionR8.Linear.groupFiniteLimits
#check @Feit.SourceMixedVaryingReductionR8.Linear.originalLocus
#check @Feit.SourceMixedVaryingReductionR8.Linear.originalAction
#check @Feit.SourceMixedVaryingReductionR8.Linear.reductionIso
#check @Feit.SourceMixedVaryingReductionR8.Unitary.torusFintype
#check @Feit.SourceMixedVaryingReductionR8.Unitary.overFiniteLimits
#check @Feit.SourceMixedVaryingReductionR8.Unitary.groupFiniteLimits
#check @Feit.SourceMixedVaryingReductionR8.Unitary.originalLocus
#check @Feit.SourceMixedVaryingReductionR8.Unitary.originalAction
#check @Feit.SourceMixedVaryingReductionR8.Unitary.reductionIso
