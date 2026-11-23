import Feit.AxiomGate
import Feit.TrialityUnipotentNormCarrierR32
import Feit.TrialityUnipotentC4LineR32
import Feit.TrialityUnipotentMatricesR33
import Feit.TrialityUnipotentEvenNormR33
import Feit.TrialityUnipotentOddCoordinatesR33
import Feit.TrialityUnipotentOddDescentR33
import Feit.TrialityUnipotentOddTorusR33
import Feit.TrialityUnipotentOddFrobeniusR33
import Feit.TrialityUnipotentOddLowerR33

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TrialityUnipotentNormCarrierR32 `Feit.TrialityUnipotentNormCarrierR32.orderedNorm_eq_normProduct
  unless declaration.toString == "_private.Feit.TrialityUnipotentNormCarrierR32.0.Feit.TrialityUnipotentNormCarrierR32.orderedNorm_eq_normProduct" do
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
  let declaration := `Feit.TrialityUnipotentNormCarrierR32.quotient_word
  unless declaration.toString == "Feit.TrialityUnipotentNormCarrierR32.quotient_word" do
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
  let declaration := `Feit.TrialityUnipotentNormCarrierR32.lower_le_normal
  unless declaration.toString == "Feit.TrialityUnipotentNormCarrierR32.lower_le_normal" do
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
  let declaration := `Feit.TrialityUnipotentNormCarrierR32.lower_card
  unless declaration.toString == "Feit.TrialityUnipotentNormCarrierR32.lower_card" do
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
  let declaration := `Feit.TrialityUnipotentNormCarrierR32.word_centralizes
  unless declaration.toString == "Feit.TrialityUnipotentNormCarrierR32.word_centralizes" do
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
  let declaration := `Feit.TrialityUnipotentNormCarrierR32.word_power
  unless declaration.toString == "Feit.TrialityUnipotentNormCarrierR32.word_power" do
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
  let declaration := `Feit.TrialityUnipotentNormCarrierR32.exists_norm_carrier
  unless declaration.toString == "Feit.TrialityUnipotentNormCarrierR32.exists_norm_carrier" do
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
  let declaration := `Feit.TrialityUnipotentC4LineR32.lowerGenerator_spans
  unless declaration.toString == "Feit.TrialityUnipotentC4LineR32.lowerGenerator_spans" do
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
  let declaration := `Feit.TrialityUnipotentC4LineR32.exists_fourth_line
  unless declaration.toString == "Feit.TrialityUnipotentC4LineR32.exists_fourth_line" do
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
  let declaration := `Feit.TrialityUnipotentC4LineR32.line_of_word_power
  unless declaration.toString == "Feit.TrialityUnipotentC4LineR32.line_of_word_power" do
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
  let declaration := `Feit.TrialityUnipotentC4LineR32.exists_norm_lower
  unless declaration.toString == "Feit.TrialityUnipotentC4LineR32.exists_norm_lower" do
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
  let declaration := `Feit.TrialityUnipotentC4LineR32.positive_line
  unless declaration.toString == "Feit.TrialityUnipotentC4LineR32.positive_line" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.oddMatrix_eq_inv
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.oddMatrix_eq_inv" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.oddMatrix_order
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.oddMatrix_order" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.oddMatrix_fixed
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.oddMatrix_fixed" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.additiveHom_injective
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.additiveHom_injective" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.additiveMatrix_commutes
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.additiveMatrix_commutes" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.additiveMatrix_one
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.additiveMatrix_one" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.evenMatrix_fixed
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.evenMatrix_fixed" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.additiveMatrix_map
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.additiveMatrix_map" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.original_odd
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.original_odd" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.original_even
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.original_even" do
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
  let declaration := `Feit.TrialityUnipotentEvenNormR33.psi_power_apply
  unless declaration.toString == "Feit.TrialityUnipotentEvenNormR33.psi_power_apply" do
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
  let declaration := `Feit.TrialityUnipotentEvenNormR33.psi_period
  unless declaration.toString == "Feit.TrialityUnipotentEvenNormR33.psi_period" do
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
  let declaration := `Feit.TrialityUnipotentEvenNormR33.norm_toAdd
  unless declaration.toString == "Feit.TrialityUnipotentEvenNormR33.norm_toAdd" do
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
  let declaration := `Feit.TrialityUnipotentEvenNormR33.norm_trace
  unless declaration.toString == "Feit.TrialityUnipotentEvenNormR33.norm_trace" do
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
  let declaration := `Feit.TrialityUnipotentEvenNormR33.exists_trace_one_norm
  unless declaration.toString == "Feit.TrialityUnipotentEvenNormR33.exists_trace_one_norm" do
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
  let declaration := `Feit.TrialityUnipotentEvenNormR33.fixed_norm_surjective
  unless declaration.toString == "Feit.TrialityUnipotentEvenNormR33.fixed_norm_surjective" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.TrialityUnipotentEvenNormR33 `Feit.TrialityUnipotentEvenNormR33.lower_of_parameter_norm
  unless declaration.toString == "_private.Feit.TrialityUnipotentEvenNormR33.0.Feit.TrialityUnipotentEvenNormR33.lower_of_parameter_norm" do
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
  let declaration := `Feit.TrialityUnipotentEvenNormR33.original_even_lower
  unless declaration.toString == "Feit.TrialityUnipotentEvenNormR33.original_even_lower" do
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
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.coordinates_norm
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.coordinates_norm" do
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
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.realPart_mul
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.realPart_mul" do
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
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.imagPart_mul
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.imagPart_mul" do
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
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.rotation_commutes
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.rotation_commutes" do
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
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.rotation_neg_one
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.rotation_neg_one" do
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
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.rotation_map_fixed
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.rotation_map_fixed" do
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
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.rotation_map_negated
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.rotation_map_negated" do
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
  let declaration := `Feit.TrialityUnipotentOddDescentR33.slMap_injective
  unless declaration.toString == "Feit.TrialityUnipotentOddDescentR33.slMap_injective" do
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
  let declaration := `Feit.TrialityUnipotentOddDescentR33.exists_sl_of_entries
  unless declaration.toString == "Feit.TrialityUnipotentOddDescentR33.exists_sl_of_entries" do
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
  let declaration := `Feit.TrialityUnipotentOddDescentR33.exists_sl_of_fixed
  unless declaration.toString == "Feit.TrialityUnipotentOddDescentR33.exists_sl_of_fixed" do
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
  let declaration := `Feit.TrialityUnipotentOddDescentR33.descend_map
  unless declaration.toString == "Feit.TrialityUnipotentOddDescentR33.descend_map" do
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
  let declaration := `Feit.TrialityUnipotentOddDescentR33.descend_equivariant
  unless declaration.toString == "Feit.TrialityUnipotentOddDescentR33.descend_equivariant" do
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
  let declaration := `Feit.TrialityUnipotentOddDescentR33.descend_commutes
  unless declaration.toString == "Feit.TrialityUnipotentOddDescentR33.descend_commutes" do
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
  let declaration := `Feit.TrialityUnipotentOddDescentR33.descend_value
  unless declaration.toString == "Feit.TrialityUnipotentOddDescentR33.descend_value" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.parameter_covariance
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.parameter_covariance" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.parameter_iterate
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.parameter_iterate" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.restriction_period
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.restriction_period" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.restricted_norm_val
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.restricted_norm_val" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.restricted_norm_surjective
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.restricted_norm_surjective" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.negOne_fixed
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.negOne_fixed" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.parameter_neg_one
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.parameter_neg_one" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.positive_frobenius_iterate
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.positive_frobenius_iterate" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.parameter_entries_fixed
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.parameter_entries_fixed" do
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
  let declaration := `Feit.TrialityUnipotentOddFrobeniusR33.exists_rotation_norm_data
  unless declaration.toString == "Feit.TrialityUnipotentOddFrobeniusR33.exists_rotation_norm_data" do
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
  let declaration := `Feit.TrialityUnipotentOddLowerR33.map_oddMatrix
  unless declaration.toString == "Feit.TrialityUnipotentOddLowerR33.map_oddMatrix" do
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
  let declaration := `Feit.TrialityUnipotentOddLowerR33.lower_from_torus
  unless declaration.toString == "Feit.TrialityUnipotentOddLowerR33.lower_from_torus" do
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
  let declaration := `Feit.TrialityUnipotentOddLowerR33.original_odd_lower
  unless declaration.toString == "Feit.TrialityUnipotentOddLowerR33.original_odd_lower" do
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
  let declaration := `Feit.TrialityUnipotentNormCarrierR32.word
  unless declaration.toString == "Feit.TrialityUnipotentNormCarrierR32.word" do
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
  let declaration := `Feit.TrialityUnipotentNormCarrierR32.lower
  unless declaration.toString == "Feit.TrialityUnipotentNormCarrierR32.lower" do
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
  let declaration := `Feit.TrialityUnipotentC4LineR32.lowerGenerator
  unless declaration.toString == "Feit.TrialityUnipotentC4LineR32.lowerGenerator" do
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
  let declaration := `Feit.TrialityUnipotentC4LineR32.Data
  unless declaration.toString == "Feit.TrialityUnipotentC4LineR32.Data" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.oddMatrix
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.oddMatrix" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.additiveMatrix
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.additiveMatrix" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.additiveHom
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.additiveHom" do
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
  let declaration := `Feit.TrialityUnipotentMatricesR33.additiveAut
  unless declaration.toString == "Feit.TrialityUnipotentMatricesR33.additiveAut" do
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
  let declaration := `Feit.TrialityUnipotentEvenNormR33.sigma
  unless declaration.toString == "Feit.TrialityUnipotentEvenNormR33.sigma" do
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
  let declaration := `Feit.TrialityUnipotentEvenNormR33.psi
  unless declaration.toString == "Feit.TrialityUnipotentEvenNormR33.psi" do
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
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.realPart
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.realPart" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.imagPart
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.imagPart" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.rotation
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.rotation" do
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
  let declaration := `Feit.TrialityUnipotentOddCoordinatesR33.rotationHom
  unless declaration.toString == "Feit.TrialityUnipotentOddCoordinatesR33.rotationHom" do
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
  let declaration := `Feit.TrialityUnipotentOddDescentR33.descend
  unless declaration.toString == "Feit.TrialityUnipotentOddDescentR33.descend" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.parameterHom
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.parameterHom" do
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
  let declaration := `Feit.TrialityUnipotentOddTorusR33.negOne
  unless declaration.toString == "Feit.TrialityUnipotentOddTorusR33.negOne" do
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
  let declaration := `Feit.TrialityUnipotentOddLowerR33.LowerConclusion
  unless declaration.toString == "Feit.TrialityUnipotentOddLowerR33.LowerConclusion" do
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
  for moduleName in #[`Feit.TrialityUnipotentNormCarrierR32, `Feit.TrialityUnipotentC4LineR32, `Feit.TrialityUnipotentMatricesR33, `Feit.TrialityUnipotentEvenNormR33, `Feit.TrialityUnipotentOddCoordinatesR33, `Feit.TrialityUnipotentOddDescentR33, `Feit.TrialityUnipotentOddTorusR33, `Feit.TrialityUnipotentOddFrobeniusR33, `Feit.TrialityUnipotentOddLowerR33] do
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
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TrialityUnipotentNormCarrierR32 `Feit.TrialityUnipotentNormCarrierR32.orderedNorm_eq_normProduct
  unless declaration.toString == "_private.Feit.TrialityUnipotentNormCarrierR32.0.Feit.TrialityUnipotentNormCarrierR32.orderedNorm_eq_normProduct" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentNormCarrierR32.quotient_word
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentNormCarrierR32.lower_le_normal
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentNormCarrierR32.lower_card
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentNormCarrierR32.word_centralizes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentNormCarrierR32.word_power
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentNormCarrierR32.exists_norm_carrier
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentC4LineR32.lowerGenerator_spans
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentC4LineR32.exists_fourth_line
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentC4LineR32.line_of_word_power
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentC4LineR32.exists_norm_lower
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentC4LineR32.positive_line
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.oddMatrix_eq_inv
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.oddMatrix_order
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.oddMatrix_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.additiveHom_injective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.additiveMatrix_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.additiveMatrix_one
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.evenMatrix_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.additiveMatrix_map
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.original_odd
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentMatricesR33.original_even
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentEvenNormR33.psi_power_apply
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentEvenNormR33.psi_period
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentEvenNormR33.norm_toAdd
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentEvenNormR33.norm_trace
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentEvenNormR33.exists_trace_one_norm
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentEvenNormR33.fixed_norm_surjective
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TrialityUnipotentEvenNormR33 `Feit.TrialityUnipotentEvenNormR33.lower_of_parameter_norm
  unless declaration.toString == "_private.Feit.TrialityUnipotentEvenNormR33.0.Feit.TrialityUnipotentEvenNormR33.lower_of_parameter_norm" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentEvenNormR33.original_even_lower
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddCoordinatesR33.coordinates_norm
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddCoordinatesR33.realPart_mul
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddCoordinatesR33.imagPart_mul
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddCoordinatesR33.rotation_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddCoordinatesR33.rotation_neg_one
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddCoordinatesR33.rotation_map_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddCoordinatesR33.rotation_map_negated
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddDescentR33.slMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddDescentR33.exists_sl_of_entries
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddDescentR33.exists_sl_of_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddDescentR33.descend_map
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddDescentR33.descend_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddDescentR33.descend_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddDescentR33.descend_value
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddTorusR33.parameter_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddTorusR33.parameter_iterate
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddTorusR33.restriction_period
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddTorusR33.restricted_norm_val
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddTorusR33.restricted_norm_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddTorusR33.negOne_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddTorusR33.parameter_neg_one
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddTorusR33.positive_frobenius_iterate
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddTorusR33.parameter_entries_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddFrobeniusR33.exists_rotation_norm_data
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddLowerR33.map_oddMatrix
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddLowerR33.lower_from_torus
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOddLowerR33.original_odd_lower
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TrialityUnipotentNormCarrierR32 `Feit.TrialityUnipotentNormCarrierR32.orderedNorm_eq_normProduct
  unless declaration.toString == "_private.Feit.TrialityUnipotentNormCarrierR32.0.Feit.TrialityUnipotentNormCarrierR32.orderedNorm_eq_normProduct" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.TrialityUnipotentNormCarrierR32.quotient_word
feit_assert_only_standard_axioms Feit.TrialityUnipotentNormCarrierR32.lower_le_normal
feit_assert_only_standard_axioms Feit.TrialityUnipotentNormCarrierR32.lower_card
feit_assert_only_standard_axioms Feit.TrialityUnipotentNormCarrierR32.word_centralizes
feit_assert_only_standard_axioms Feit.TrialityUnipotentNormCarrierR32.word_power
feit_assert_only_standard_axioms Feit.TrialityUnipotentNormCarrierR32.exists_norm_carrier
feit_assert_only_standard_axioms Feit.TrialityUnipotentC4LineR32.lowerGenerator_spans
feit_assert_only_standard_axioms Feit.TrialityUnipotentC4LineR32.exists_fourth_line
feit_assert_only_standard_axioms Feit.TrialityUnipotentC4LineR32.line_of_word_power
feit_assert_only_standard_axioms Feit.TrialityUnipotentC4LineR32.exists_norm_lower
feit_assert_only_standard_axioms Feit.TrialityUnipotentC4LineR32.positive_line
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.oddMatrix_eq_inv
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.oddMatrix_order
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.oddMatrix_fixed
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.additiveHom_injective
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.additiveMatrix_commutes
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.additiveMatrix_one
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.evenMatrix_fixed
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.additiveMatrix_map
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.original_odd
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.original_even
feit_assert_only_standard_axioms Feit.TrialityUnipotentEvenNormR33.psi_power_apply
feit_assert_only_standard_axioms Feit.TrialityUnipotentEvenNormR33.psi_period
feit_assert_only_standard_axioms Feit.TrialityUnipotentEvenNormR33.norm_toAdd
feit_assert_only_standard_axioms Feit.TrialityUnipotentEvenNormR33.norm_trace
feit_assert_only_standard_axioms Feit.TrialityUnipotentEvenNormR33.exists_trace_one_norm
feit_assert_only_standard_axioms Feit.TrialityUnipotentEvenNormR33.fixed_norm_surjective
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TrialityUnipotentEvenNormR33 `Feit.TrialityUnipotentEvenNormR33.lower_of_parameter_norm
  unless declaration.toString == "_private.Feit.TrialityUnipotentEvenNormR33.0.Feit.TrialityUnipotentEvenNormR33.lower_of_parameter_norm" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.TrialityUnipotentEvenNormR33.original_even_lower
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddCoordinatesR33.coordinates_norm
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddCoordinatesR33.realPart_mul
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddCoordinatesR33.imagPart_mul
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddCoordinatesR33.rotation_commutes
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddCoordinatesR33.rotation_neg_one
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddCoordinatesR33.rotation_map_fixed
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddCoordinatesR33.rotation_map_negated
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddDescentR33.slMap_injective
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddDescentR33.exists_sl_of_entries
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddDescentR33.exists_sl_of_fixed
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddDescentR33.descend_map
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddDescentR33.descend_equivariant
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddDescentR33.descend_commutes
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddDescentR33.descend_value
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.parameter_covariance
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.parameter_iterate
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.restriction_period
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.restricted_norm_val
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.restricted_norm_surjective
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.negOne_fixed
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.parameter_neg_one
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.positive_frobenius_iterate
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.parameter_entries_fixed
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddFrobeniusR33.exists_rotation_norm_data
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddLowerR33.map_oddMatrix
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddLowerR33.lower_from_torus
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddLowerR33.original_odd_lower
feit_assert_only_standard_axioms Feit.TrialityUnipotentNormCarrierR32.word
feit_assert_only_standard_axioms Feit.TrialityUnipotentNormCarrierR32.lower
feit_assert_only_standard_axioms Feit.TrialityUnipotentC4LineR32.lowerGenerator
feit_assert_only_standard_axioms Feit.TrialityUnipotentC4LineR32.Data
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.oddMatrix
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.additiveMatrix
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.additiveHom
feit_assert_only_standard_axioms Feit.TrialityUnipotentMatricesR33.additiveAut
feit_assert_only_standard_axioms Feit.TrialityUnipotentEvenNormR33.sigma
feit_assert_only_standard_axioms Feit.TrialityUnipotentEvenNormR33.psi
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddCoordinatesR33.rotation
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddCoordinatesR33.rotationHom
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddDescentR33.descend
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.parameterHom
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddTorusR33.negOne
feit_assert_only_standard_axioms Feit.TrialityUnipotentOddLowerR33.LowerConclusion
feit_assert_module_axioms Feit.TrialityUnipotentNormCarrierR32
feit_assert_module_axioms Feit.TrialityUnipotentC4LineR32
feit_assert_module_axioms Feit.TrialityUnipotentMatricesR33
feit_assert_module_axioms Feit.TrialityUnipotentEvenNormR33
feit_assert_module_axioms Feit.TrialityUnipotentOddCoordinatesR33
feit_assert_module_axioms Feit.TrialityUnipotentOddDescentR33
feit_assert_module_axioms Feit.TrialityUnipotentOddTorusR33
feit_assert_module_axioms Feit.TrialityUnipotentOddFrobeniusR33
feit_assert_module_axioms Feit.TrialityUnipotentOddLowerR33
