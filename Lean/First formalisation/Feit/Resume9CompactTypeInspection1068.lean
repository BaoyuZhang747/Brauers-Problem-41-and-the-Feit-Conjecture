import Feit.RationalS3ExtensionR11

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.RationalS3ExtensionR11.bottomCharacter_apply
#check @Feit.RationalS3ExtensionR11.bottomCharacter_field
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.RationalS3ExtensionR11 `Feit.RationalS3ExtensionR11.normalEquiv_conjugation
  unless declaration.toString == "_private.Feit.RationalS3ExtensionR11.0.Feit.RationalS3ExtensionR11.normalEquiv_conjugation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.RationalS3ExtensionR11.bottomCharacter_invariant
#check @Feit.RationalS3ExtensionR11.local_extension
#check @Feit.RationalS3ExtensionR11.exists_rational_extension
#check @Feit.RationalS3ExtensionR11.bottomCharacter
