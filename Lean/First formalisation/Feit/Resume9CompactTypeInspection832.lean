import Feit.VaryingSkewLangReductionR8

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.VaryingSkewLangReductionR8.original_square
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.source_object_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.source_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.target_object_eq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.target_object_eq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.action_hom_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.action_hom_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.reduction_hom_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.reduction_hom_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.original_action_hom_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.original_action_hom_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.raw_equivariance
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.raw_equivariance" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.transfer_square_heq
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.transfer_square_heq" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.VaryingSkewLangReductionR8.reduction_equivariant
#check @Feit.VaryingSkewLangReductionR8.reduction_zero
#check @Feit.VaryingSkewLangReductionR8.overFiniteLimits
#check @Feit.VaryingSkewLangReductionR8.groupFiniteLimits
#check @Feit.VaryingSkewLangReductionR8.radicalQuotient
#check @Feit.VaryingSkewLangReductionR8.headQuotient
#check @Feit.VaryingSkewLangReductionR8.intersectionProductQuotient
#check @Feit.VaryingSkewLangReductionR8.originalStep
#check @Feit.VaryingSkewLangReductionR8.originalLocus
#check @Feit.VaryingSkewLangReductionR8.reductionIso
#check @Feit.VaryingSkewLangReductionR8.originalAction
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.isoSource
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.isoSource" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.VaryingSkewLangReductionR8 `Feit.VaryingSkewLangReductionR8.isoTarget
  unless declaration.toString == "_private.Feit.VaryingSkewLangReductionR8.0.Feit.VaryingSkewLangReductionR8.isoTarget" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
