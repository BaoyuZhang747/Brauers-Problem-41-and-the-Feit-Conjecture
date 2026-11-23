import Feit.SourceLeviSkewResultProjectionsR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceLeviSkewResultProjectionsR10 `Feit.SourceLeviSkewResultProjectionsR10.unpack
  unless declaration.toString == "_private.Feit.SourceLeviSkewResultProjectionsR10.0.Feit.SourceLeviSkewResultProjectionsR10.unpack" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourceLeviSkewResultProjectionsR10.power
#check @Feit.SourceLeviSkewResultProjectionsR10.commutation
#check @Feit.SourceLeviSkewResultProjectionsR10.fixedEquiv_value
#check @Feit.SourceLeviSkewResultProjectionsR10.fixedEquiv_inverse
#check @Feit.SourceLeviSkewResultProjectionsR10.fixedEquiv_inclusion
#check @Feit.SourceLeviSkewResultProjectionsR10.overFiniteLimits
#check @Feit.SourceLeviSkewResultProjectionsR10.groupFiniteLimits
#check @Feit.SourceLeviSkewResultProjectionsR10.fixedEquiv
