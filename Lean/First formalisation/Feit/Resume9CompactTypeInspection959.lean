import Feit.TypeAOrderedTorusReturnR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.TypeAOrderedTorusReturnR10.primal_mem_iff
#check @Feit.TypeAOrderedTorusReturnR10.dual_mem_iff
#check @Feit.TypeAOrderedTorusReturnR10.primalTorusEquiv_value
#check @Feit.TypeAOrderedTorusReturnR10.dualTorusEquiv_value
#check @Feit.TypeAOrderedTorusReturnR10.primalTorus
#check @Feit.TypeAOrderedTorusReturnR10.dualTorus
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeAOrderedTorusReturnR10 `Feit.TypeAOrderedTorusReturnR10.restrictEquiv
  unless declaration.toString == "_private.Feit.TypeAOrderedTorusReturnR10.0.Feit.TypeAOrderedTorusReturnR10.restrictEquiv" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.TypeAOrderedTorusReturnR10.primalTorusEquiv
#check @Feit.TypeAOrderedTorusReturnR10.dualTorusEquiv
