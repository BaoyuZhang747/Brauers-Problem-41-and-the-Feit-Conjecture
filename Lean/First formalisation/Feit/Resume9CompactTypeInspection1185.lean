import Feit.SourcePacketIncidenceFieldsR13

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourcePacketIncidenceFieldsR13 `Feit.SourcePacketIncidenceFieldsR13.image_range_eq_of_fixed
  unless declaration.toString == "_private.Feit.SourcePacketIncidenceFieldsR13.0.Feit.SourcePacketIncidenceFieldsR13.image_range_eq_of_fixed" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourcePacketIncidenceFieldsR13 `Feit.SourcePacketIncidenceFieldsR13.inflated_pairing_galois
  unless declaration.toString == "_private.Feit.SourcePacketIncidenceFieldsR13.0.Feit.SourcePacketIncidenceFieldsR13.inflated_pairing_galois" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.SourcePacketIncidenceFieldsR13.fixed_iff
#check @Feit.SourcePacketIncidenceFieldsR13.field_eq
