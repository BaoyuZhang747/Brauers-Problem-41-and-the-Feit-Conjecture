import Feit.TypeA4LongestWordUnitR13

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.TypeA4LongestWordUnitR13.deltaUnit_conjugates_simple
#check @Feit.TypeA4LongestWordUnitR13.deltaUnit_val
#check @Feit.TypeA4LongestWordUnitR13.map_delta_of_generators
#check @Feit.TypeA4LongestWordUnitR13.simpleUnit_val
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordUnitR13 `Feit.TypeA4LongestWordUnitR13.quadratic_left
  unless declaration.toString == "_private.Feit.TypeA4LongestWordUnitR13.0.Feit.TypeA4LongestWordUnitR13.quadratic_left" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeA4LongestWordUnitR13 `Feit.TypeA4LongestWordUnitR13.quadratic_right
  unless declaration.toString == "_private.Feit.TypeA4LongestWordUnitR13.0.Feit.TypeA4LongestWordUnitR13.quadratic_right" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeA4LongestWordUnitR13.simpleUnit
#check @Feit.TypeA4LongestWordUnitR13.deltaUnit
