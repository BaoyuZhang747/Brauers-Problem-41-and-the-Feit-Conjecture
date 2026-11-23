import Feit.AxiomGate
import Feit.G2OriginalIsolatedOddR29
import Feit.G2IsolatedRationalInversionR30
import Feit.G2IsolatedFieldParameterR30
import Feit.G2IsolatedJordanAdapterR30
import Feit.G2OriginalIsolatedNonsplitR30

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.odd_of_power_mod_three
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.odd_of_power_mod_three" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.equivalence_inr
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.equivalence_inr" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.action_eq
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.action_eq" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.centralizer_eq_bot
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.centralizer_eq_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.action_image
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.action_image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.stabilizer_eq_top
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.stabilizer_eq_top" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.original_realization
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.original_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedRationalInversionR30.conjugationAut_val
  unless declaration.toString == "Feit.G2IsolatedRationalInversionR30.conjugationAut_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedRationalInversionR30.conjugation_compatible
  unless declaration.toString == "Feit.G2IsolatedRationalInversionR30.conjugation_compatible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedRationalInversionR30.exists_rational_inverter
  unless declaration.toString == "Feit.G2IsolatedRationalInversionR30.exists_rational_inverter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedRationalInversionR30.order_three_power
  unless declaration.toString == "Feit.G2IsolatedRationalInversionR30.order_three_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedRationalInversionR30.power_conjugator
  unless declaration.toString == "Feit.G2IsolatedRationalInversionR30.power_conjugator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedFieldParameterR30.fieldParameter_val
  unless declaration.toString == "Feit.G2IsolatedFieldParameterR30.fieldParameter_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedFieldParameterR30.geometric_inverter
  unless declaration.toString == "Feit.G2IsolatedFieldParameterR30.geometric_inverter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedFieldParameterR30.geometric_transporter
  unless declaration.toString == "Feit.G2IsolatedFieldParameterR30.geometric_transporter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedFieldParameterR30.exists_rational_transporter
  unless declaration.toString == "Feit.G2IsolatedFieldParameterR30.exists_rational_transporter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedFieldParameterR30.power_commutes
  unless declaration.toString == "Feit.G2IsolatedFieldParameterR30.power_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2IsolatedJordanAdapterR30 `Feit.G2IsolatedJordanAdapterR30.degree_injective
  unless declaration.toString == "_private.Feit.G2IsolatedJordanAdapterR30.0.Feit.G2IsolatedJordanAdapterR30.degree_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.field_le_bot
  unless declaration.toString == "Feit.G2IsolatedJordanAdapterR30.field_le_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.field_invariant
  unless declaration.toString == "Feit.G2IsolatedJordanAdapterR30.field_invariant" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.recognition_character
  unless declaration.toString == "Feit.G2IsolatedJordanAdapterR30.recognition_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius_apply
  unless declaration.toString == "Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedNonsplitR30.original_realization
  unless declaration.toString == "Feit.G2OriginalIsolatedNonsplitR30.original_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.FieldRecognition
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.FieldRecognition" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  match info with
  | .inductInfo _ => pure ()
  | _ => throwError "Expected exact inductive source interface"
  unless (info.value? (allowOpaque := true)).isNone do
    throwError "Inductive interface unexpectedly has a value"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL_TYPE_ONLY {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueAbsent=true"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Inductive source interface type contains sorry"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.NonsplitJordanRecognition
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.NonsplitJordanRecognition" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  match info with
  | .inductInfo _ => pure ()
  | _ => throwError "Expected exact inductive source interface"
  unless (info.value? (allowOpaque := true)).isNone do
    throwError "Inductive interface unexpectedly has a value"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL_TYPE_ONLY {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueAbsent=true"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Inductive source interface type contains sorry"
run_cmd do
  let declaration := `Feit.G2IsolatedRationalInversionR30.conjugationMulAction
  unless declaration.toString == "Feit.G2IsolatedRationalInversionR30.conjugationMulAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedRationalInversionR30.conjugationAut
  unless declaration.toString == "Feit.G2IsolatedRationalInversionR30.conjugationAut" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedRationalInversionR30.centralizerFrobenius
  unless declaration.toString == "Feit.G2IsolatedRationalInversionR30.centralizerFrobenius" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedFieldParameterR30.fieldParameter
  unless declaration.toString == "Feit.G2IsolatedFieldParameterR30.fieldParameter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.unitaryDegree
  unless declaration.toString == "Feit.G2IsolatedJordanAdapterR30.unitaryDegree" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.RootPower
  unless declaration.toString == "Feit.G2IsolatedJordanAdapterR30.RootPower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.JordanSource
  unless declaration.toString == "Feit.G2IsolatedJordanAdapterR30.JordanSource" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  match info with
  | .inductInfo _ => pure ()
  | _ => throwError "Expected exact inductive source interface"
  unless (info.value? (allowOpaque := true)).isNone do
    throwError "Inductive interface unexpectedly has a value"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL_TYPE_ONLY {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueAbsent=true"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Inductive source interface type contains sorry"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.recognition
  unless declaration.toString == "Feit.G2IsolatedJordanAdapterR30.recognition" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius
  unless declaration.toString == "Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.G2OriginalIsolatedOddR29, `Feit.G2IsolatedRationalInversionR30, `Feit.G2IsolatedFieldParameterR30, `Feit.G2IsolatedJordanAdapterR30, `Feit.G2OriginalIsolatedNonsplitR30] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalIsolatedOddR29.odd_of_power_mod_three
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalIsolatedOddR29.equivalence_inr
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalIsolatedOddR29.action_eq
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalIsolatedOddR29.centralizer_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalIsolatedOddR29.action_image
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalIsolatedOddR29.stabilizer_eq_top
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalIsolatedOddR29.original_realization
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedRationalInversionR30.conjugationAut_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedRationalInversionR30.conjugation_compatible
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedRationalInversionR30.exists_rational_inverter
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedRationalInversionR30.order_three_power
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedRationalInversionR30.power_conjugator
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedFieldParameterR30.fieldParameter_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedFieldParameterR30.geometric_inverter
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedFieldParameterR30.geometric_transporter
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedFieldParameterR30.exists_rational_transporter
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedFieldParameterR30.power_commutes
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2IsolatedJordanAdapterR30 `Feit.G2IsolatedJordanAdapterR30.degree_injective
  unless declaration.toString == "_private.Feit.G2IsolatedJordanAdapterR30.0.Feit.G2IsolatedJordanAdapterR30.degree_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedJordanAdapterR30.field_le_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedJordanAdapterR30.field_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.G2IsolatedJordanAdapterR30.recognition_character
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius_apply
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalIsolatedNonsplitR30.original_realization
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedNonsplitR30.original_realization
  unless declaration.toString == "Feit.G2OriginalIsolatedNonsplitR30.original_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.JordanSource
  unless declaration.toString == "Feit.G2IsolatedJordanAdapterR30.JordanSource" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.recognition
  unless declaration.toString == "Feit.G2IsolatedJordanAdapterR30.recognition" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.FieldRecognition
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.FieldRecognition" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.original_realization
  unless declaration.toString == "Feit.G2OriginalIsolatedOddR29.original_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalIsolatedOddR29.FieldRecognition"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2OriginalIsolatedOddR29.FieldRecognition
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalIsolatedOddR29.FieldRecognition"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalIsolatedOddR29.NonsplitJordanRecognition"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2OriginalIsolatedOddR29.NonsplitJordanRecognition
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalIsolatedOddR29.NonsplitJordanRecognition"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2IsolatedRationalInversionR30.conjugationMulAction"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2IsolatedRationalInversionR30.conjugationMulAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2IsolatedRationalInversionR30.conjugationMulAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2IsolatedRationalInversionR30.conjugationAut"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2IsolatedRationalInversionR30.conjugationAut
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2IsolatedRationalInversionR30.conjugationAut"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2IsolatedRationalInversionR30.centralizerFrobenius"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2IsolatedRationalInversionR30.centralizerFrobenius
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2IsolatedRationalInversionR30.centralizerFrobenius"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2IsolatedFieldParameterR30.fieldParameter"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2IsolatedFieldParameterR30.fieldParameter
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2IsolatedFieldParameterR30.fieldParameter"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2IsolatedJordanAdapterR30.unitaryDegree"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2IsolatedJordanAdapterR30.unitaryDegree
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2IsolatedJordanAdapterR30.unitaryDegree"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2IsolatedJordanAdapterR30.RootPower"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2IsolatedJordanAdapterR30.RootPower
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2IsolatedJordanAdapterR30.RootPower"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2IsolatedJordanAdapterR30.JordanSource"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2IsolatedJordanAdapterR30.JordanSource
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2IsolatedJordanAdapterR30.JordanSource"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2IsolatedJordanAdapterR30.recognition"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2IsolatedJordanAdapterR30.recognition
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2IsolatedJordanAdapterR30.recognition"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.FieldRecognition.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2OriginalIsolatedOddR29.NonsplitJordanRecognition.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2IsolatedJordanAdapterR30.JordanSource.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedOddR29.odd_of_power_mod_three
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedOddR29.equivalence_inr
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedOddR29.action_eq
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedOddR29.centralizer_eq_bot
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedOddR29.action_image
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedOddR29.stabilizer_eq_top
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedOddR29.original_realization
feit_assert_only_standard_axioms Feit.G2IsolatedRationalInversionR30.conjugationAut_val
feit_assert_only_standard_axioms Feit.G2IsolatedRationalInversionR30.conjugation_compatible
feit_assert_only_standard_axioms Feit.G2IsolatedRationalInversionR30.exists_rational_inverter
feit_assert_only_standard_axioms Feit.G2IsolatedRationalInversionR30.order_three_power
feit_assert_only_standard_axioms Feit.G2IsolatedRationalInversionR30.power_conjugator
feit_assert_only_standard_axioms Feit.G2IsolatedFieldParameterR30.fieldParameter_val
feit_assert_only_standard_axioms Feit.G2IsolatedFieldParameterR30.geometric_inverter
feit_assert_only_standard_axioms Feit.G2IsolatedFieldParameterR30.geometric_transporter
feit_assert_only_standard_axioms Feit.G2IsolatedFieldParameterR30.exists_rational_transporter
feit_assert_only_standard_axioms Feit.G2IsolatedFieldParameterR30.power_commutes
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2IsolatedJordanAdapterR30 `Feit.G2IsolatedJordanAdapterR30.degree_injective
  unless declaration.toString == "_private.Feit.G2IsolatedJordanAdapterR30.0.Feit.G2IsolatedJordanAdapterR30.degree_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2IsolatedJordanAdapterR30.field_le_bot
feit_assert_only_standard_axioms Feit.G2IsolatedJordanAdapterR30.field_invariant
feit_assert_only_standard_axioms Feit.G2IsolatedJordanAdapterR30.recognition_character
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius_apply
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedNonsplitR30.original_realization
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedOddR29.FieldRecognition
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedOddR29.NonsplitJordanRecognition
feit_assert_only_standard_axioms Feit.G2IsolatedRationalInversionR30.conjugationMulAction
feit_assert_only_standard_axioms Feit.G2IsolatedRationalInversionR30.conjugationAut
feit_assert_only_standard_axioms Feit.G2IsolatedRationalInversionR30.centralizerFrobenius
feit_assert_only_standard_axioms Feit.G2IsolatedFieldParameterR30.fieldParameter
feit_assert_only_standard_axioms Feit.G2IsolatedJordanAdapterR30.unitaryDegree
feit_assert_only_standard_axioms Feit.G2IsolatedJordanAdapterR30.RootPower
feit_assert_only_standard_axioms Feit.G2IsolatedJordanAdapterR30.JordanSource
feit_assert_only_standard_axioms Feit.G2IsolatedJordanAdapterR30.recognition
feit_assert_only_standard_axioms Feit.G2OriginalIsolatedNonsplitR30.dualPointFrobenius
feit_assert_module_axioms Feit.G2OriginalIsolatedOddR29
feit_assert_module_axioms Feit.G2IsolatedRationalInversionR30
feit_assert_module_axioms Feit.G2IsolatedFieldParameterR30
feit_assert_module_axioms Feit.G2IsolatedJordanAdapterR30
feit_assert_module_axioms Feit.G2OriginalIsolatedNonsplitR30
