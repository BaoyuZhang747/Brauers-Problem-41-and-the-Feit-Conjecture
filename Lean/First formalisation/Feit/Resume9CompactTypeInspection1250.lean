import Feit.TypeA4LongestWordR13

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.TypeA4LongestWordR13.delta_mul_simple
#check @Feit.TypeA4LongestWordR13.delta_sq_central
#check @Feit.TypeA4LongestWordR13.delta_sq_mul_simple
#check @Feit.TypeA4LongestWordR13.opposition_word
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordR13 `Feit.TypeA4LongestWordR13.braid_step
  unless declaration.toString == "_private.Feit.TypeA4LongestWordR13.0.Feit.TypeA4LongestWordR13.braid_step" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordR13 `Feit.TypeA4LongestWordR13.in_context
  unless declaration.toString == "_private.Feit.TypeA4LongestWordR13.0.Feit.TypeA4LongestWordR13.in_context" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordR13 `Feit.TypeA4LongestWordR13.swap_step
  unless declaration.toString == "_private.Feit.TypeA4LongestWordR13.0.Feit.TypeA4LongestWordR13.swap_step" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordR13 `Feit.TypeA4LongestWordR13.word_append
  unless declaration.toString == "_private.Feit.TypeA4LongestWordR13.0.Feit.TypeA4LongestWordR13.word_append" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeA4LongestWordR13.simple
#check @Feit.TypeA4LongestWordR13.longestWord
#check @Feit.TypeA4LongestWordR13.delta
