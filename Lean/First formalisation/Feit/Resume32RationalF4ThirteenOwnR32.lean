import Feit.AxiomGate
import Feit.F4RationalGradedFamilyR31
import Feit.F4RationalOddTwistR31
import Feit.F4RationalCuspidalGlobalR31
import Feit.F4RationalOriginalLocalJoinR31
import Feit.F4RationalScalarLinesR32
import Feit.F4RationalLocalScalarJoinR32
import Feit.F4RationalCompletedLocalReturnsR32
import Feit.F4RationalCuspidalMatchedR31
import Feit.PositiveDivisiblePolynomialExtractionR31
import Feit.FiniteLaurentCoefficientExtractionR32
import Feit.F4HeckeFourierPolynomialSumsR32
import Feit.F4FullWeightFamilySelectionR32
import Feit.F4NativePolynomialFamilySelectionR32

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.F4RationalGradedFamilyR31.character_subgroup
  unless declaration.toString == "Feit.F4RationalGradedFamilyR31.character_subgroup" do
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
  let declaration := `Feit.F4RationalGradedFamilyR31.character_return
  unless declaration.toString == "Feit.F4RationalGradedFamilyR31.character_return" do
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
  let declaration := `Feit.F4RationalGradedFamilyR31.exists_virtual_family
  unless declaration.toString == "Feit.F4RationalGradedFamilyR31.exists_virtual_family" do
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
  let declaration := `Feit.F4RationalGradedFamilyR31.exists_extension
  unless declaration.toString == "Feit.F4RationalGradedFamilyR31.exists_extension" do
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
  let declaration := `Feit.F4RationalOddTwistR31.exists_extension
  unless declaration.toString == "Feit.F4RationalOddTwistR31.exists_extension" do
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
  let declaration := `Feit.F4RationalCuspidalGlobalR31.Internal.exists_original_returns
  unless declaration.toString == "Feit.F4RationalCuspidalGlobalR31.Internal.exists_original_returns" do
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
  let declaration := `Feit.F4RationalCuspidalGlobalR31.exists_original_returns
  unless declaration.toString == "Feit.F4RationalCuspidalGlobalR31.exists_original_returns" do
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
  let declaration := `Feit.F4RationalOriginalLocalJoinR31.exists_extension
  unless declaration.toString == "Feit.F4RationalOriginalLocalJoinR31.exists_extension" do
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
  let declaration := `Feit.F4RationalScalarLinesR32.minus_scalar_data
  unless declaration.toString == "Feit.F4RationalScalarLinesR32.minus_scalar_data" do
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
  let declaration := `Feit.F4RationalScalarLinesR32.plus_scalar_data
  unless declaration.toString == "Feit.F4RationalScalarLinesR32.plus_scalar_data" do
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
  let declaration := `Feit.F4RationalLocalScalarJoinR32.exists_extension
  unless declaration.toString == "Feit.F4RationalLocalScalarJoinR32.exists_extension" do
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
  let declaration := `Feit.F4RationalCompletedLocalReturnsR32.internal_joined_local_returns
  unless declaration.toString == "Feit.F4RationalCompletedLocalReturnsR32.internal_joined_local_returns" do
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
  let declaration := `Feit.F4RationalCuspidalMatchedR31.positive_matched
  unless declaration.toString == "Feit.F4RationalCuspidalMatchedR31.positive_matched" do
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
  let declaration := `Feit.F4RationalCuspidalMatchedR31.negative_matched
  unless declaration.toString == "Feit.F4RationalCuspidalMatchedR31.negative_matched" do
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
  let declaration := `Feit.PositiveDivisiblePolynomialExtractionR31.eq_of_positive_divisible_evaluations
  unless declaration.toString == "Feit.PositiveDivisiblePolynomialExtractionR31.eq_of_positive_divisible_evaluations" do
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
  let declaration := `Feit.PositiveDivisiblePolynomialExtractionR31.coeff_eq_of_positive_divisible_evaluations
  unless declaration.toString == "Feit.PositiveDivisiblePolynomialExtractionR31.coeff_eq_of_positive_divisible_evaluations" do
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
  let declaration := `Feit.FiniteLaurentCoefficientExtractionR32.shift_nonneg
  unless declaration.toString == "Feit.FiniteLaurentCoefficientExtractionR32.shift_nonneg" do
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
  let declaration := `Feit.FiniteLaurentCoefficientExtractionR32.shifted_eval
  unless declaration.toString == "Feit.FiniteLaurentCoefficientExtractionR32.shifted_eval" do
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
  let declaration := `Feit.FiniteLaurentCoefficientExtractionR32.shifted_coeff
  unless declaration.toString == "Feit.FiniteLaurentCoefficientExtractionR32.shifted_coeff" do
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
  let declaration := `Feit.FiniteLaurentCoefficientExtractionR32.coeff_eq_of_laurent_evaluations
  unless declaration.toString == "Feit.FiniteLaurentCoefficientExtractionR32.coeff_eq_of_laurent_evaluations" do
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
  let declaration := `Feit.F4HeckeFourierPolynomialSumsR32.w8_minus_polynomial
  unless declaration.toString == "Feit.F4HeckeFourierPolynomialSumsR32.w8_minus_polynomial" do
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
  let declaration := `Feit.F4HeckeFourierPolynomialSumsR32.w4_first_plus_polynomial
  unless declaration.toString == "Feit.F4HeckeFourierPolynomialSumsR32.w4_first_plus_polynomial" do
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
  let declaration := `Feit.F4HeckeFourierPolynomialSumsR32.w4_second_plus_polynomial
  unless declaration.toString == "Feit.F4HeckeFourierPolynomialSumsR32.w4_second_plus_polynomial" do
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
  let declaration := `Feit.F4FullWeightFamilySelectionR32.selected_signed_sum
  unless declaration.toString == "Feit.F4FullWeightFamilySelectionR32.selected_signed_sum" do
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
  let declaration := `Feit.F4FullWeightFamilySelectionR32.trace_to_rational_evaluations
  unless declaration.toString == "Feit.F4FullWeightFamilySelectionR32.trace_to_rational_evaluations" do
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
  let declaration := `Feit.F4FullWeightFamilySelectionR32.selected_signed_degree_eq
  unless declaration.toString == "Feit.F4FullWeightFamilySelectionR32.selected_signed_degree_eq" do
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
  let declaration := `Feit.F4NativePolynomialFamilySelectionR32.minus_selected_data
  unless declaration.toString == "Feit.F4NativePolynomialFamilySelectionR32.minus_selected_data" do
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
  let declaration := `Feit.F4NativePolynomialFamilySelectionR32.first_plus_selected_data
  unless declaration.toString == "Feit.F4NativePolynomialFamilySelectionR32.first_plus_selected_data" do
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
  let declaration := `Feit.F4NativePolynomialFamilySelectionR32.second_plus_selected_data
  unless declaration.toString == "Feit.F4NativePolynomialFamilySelectionR32.second_plus_selected_data" do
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
  let declaration := `Feit.F4RationalGradedFamilyR31.Data
  unless declaration.toString == "Feit.F4RationalGradedFamilyR31.Data" do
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
  let declaration := `Feit.F4RationalGradedFamilyR31.representation
  unless declaration.toString == "Feit.F4RationalGradedFamilyR31.representation" do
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
  let declaration := `Feit.F4RationalCuspidalGlobalR31.Internal.Models
  unless declaration.toString == "Feit.F4RationalCuspidalGlobalR31.Internal.Models" do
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
  let declaration := `Feit.F4RationalCuspidalGlobalR31.Internal.completionCharZero
  unless declaration.toString == "Feit.F4RationalCuspidalGlobalR31.Internal.completionCharZero" do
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
  let declaration := `Feit.F4RationalCuspidalGlobalR31.Internal.closureCharZero
  unless declaration.toString == "Feit.F4RationalCuspidalGlobalR31.Internal.closureCharZero" do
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
  let declaration := `Feit.F4RationalCuspidalGlobalR31.Internal.JoinedLocalReturns
  unless declaration.toString == "Feit.F4RationalCuspidalGlobalR31.Internal.JoinedLocalReturns" do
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
  let declaration := `Feit.F4RationalCuspidalGlobalR31.Models
  unless declaration.toString == "Feit.F4RationalCuspidalGlobalR31.Models" do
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
  let declaration := `Feit.F4RationalCuspidalGlobalR31.JoinedLocalReturns
  unless declaration.toString == "Feit.F4RationalCuspidalGlobalR31.JoinedLocalReturns" do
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
  let declaration := `Feit.F4RationalLocalScalarJoinR32.eigenvalue
  unless declaration.toString == "Feit.F4RationalLocalScalarJoinR32.eigenvalue" do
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
  let declaration := `Feit.F4RationalCompletedLocalReturnsR32.localEmbedding
  unless declaration.toString == "Feit.F4RationalCompletedLocalReturnsR32.localEmbedding" do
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
  let declaration := `Feit.F4RationalCompletedLocalReturnsR32.original_joined_local_returns
  unless declaration.toString == "Feit.F4RationalCompletedLocalReturnsR32.original_joined_local_returns" do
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
  let declaration := `Feit.F4RationalCompletedLocalReturnsR32.completionCharZero
  unless declaration.toString == "Feit.F4RationalCompletedLocalReturnsR32.completionCharZero" do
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
  let declaration := `Feit.F4RationalCompletedLocalReturnsR32.closureCharZero
  unless declaration.toString == "Feit.F4RationalCompletedLocalReturnsR32.closureCharZero" do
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
  let declaration := `Feit.FiniteLaurentCoefficientExtractionR32.shift
  unless declaration.toString == "Feit.FiniteLaurentCoefficientExtractionR32.shift" do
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
  let declaration := `Feit.FiniteLaurentCoefficientExtractionR32.shiftedPolynomial
  unless declaration.toString == "Feit.FiniteLaurentCoefficientExtractionR32.shiftedPolynomial" do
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
  let declaration := `Feit.F4HeckeFourierPolynomialSumsR32.w8Values
  unless declaration.toString == "Feit.F4HeckeFourierPolynomialSumsR32.w8Values" do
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
  let declaration := `Feit.F4HeckeFourierPolynomialSumsR32.w4Values
  unless declaration.toString == "Feit.F4HeckeFourierPolynomialSumsR32.w4Values" do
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
  let declaration := `Feit.F4HeckeFourierPolynomialSumsR32.fourier
  unless declaration.toString == "Feit.F4HeckeFourierPolynomialSumsR32.fourier" do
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
  let declaration := `Feit.F4FullWeightFamilySelectionR32.FullData
  unless declaration.toString == "Feit.F4FullWeightFamilySelectionR32.FullData" do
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
  let declaration := `Feit.F4FullWeightFamilySelectionR32.selectedData
  unless declaration.toString == "Feit.F4FullWeightFamilySelectionR32.selectedData" do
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
  for moduleName in #[`Feit.F4RationalGradedFamilyR31, `Feit.F4RationalOddTwistR31, `Feit.F4RationalCuspidalGlobalR31, `Feit.F4RationalOriginalLocalJoinR31, `Feit.F4RationalScalarLinesR32, `Feit.F4RationalLocalScalarJoinR32, `Feit.F4RationalCompletedLocalReturnsR32, `Feit.F4RationalCuspidalMatchedR31, `Feit.PositiveDivisiblePolynomialExtractionR31, `Feit.FiniteLaurentCoefficientExtractionR32, `Feit.F4HeckeFourierPolynomialSumsR32, `Feit.F4FullWeightFamilySelectionR32, `Feit.F4NativePolynomialFamilySelectionR32] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalGradedFamilyR31.character_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalGradedFamilyR31.character_return
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalGradedFamilyR31.exists_virtual_family
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalGradedFamilyR31.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalOddTwistR31.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalGlobalR31.Internal.exists_original_returns
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalGlobalR31.exists_original_returns
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalOriginalLocalJoinR31.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalScalarLinesR32.minus_scalar_data
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalScalarLinesR32.plus_scalar_data
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalLocalScalarJoinR32.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCompletedLocalReturnsR32.internal_joined_local_returns
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalMatchedR31.positive_matched
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalMatchedR31.negative_matched
feit_assert_no_direct_conclusion_hypothesis Feit.PositiveDivisiblePolynomialExtractionR31.eq_of_positive_divisible_evaluations
feit_assert_no_direct_conclusion_hypothesis Feit.PositiveDivisiblePolynomialExtractionR31.coeff_eq_of_positive_divisible_evaluations
feit_assert_no_direct_conclusion_hypothesis Feit.FiniteLaurentCoefficientExtractionR32.shift_nonneg
feit_assert_no_direct_conclusion_hypothesis Feit.FiniteLaurentCoefficientExtractionR32.shifted_eval
feit_assert_no_direct_conclusion_hypothesis Feit.FiniteLaurentCoefficientExtractionR32.shifted_coeff
feit_assert_no_direct_conclusion_hypothesis Feit.FiniteLaurentCoefficientExtractionR32.coeff_eq_of_laurent_evaluations
feit_assert_no_direct_conclusion_hypothesis Feit.F4HeckeFourierPolynomialSumsR32.w8_minus_polynomial
feit_assert_no_direct_conclusion_hypothesis Feit.F4HeckeFourierPolynomialSumsR32.w4_first_plus_polynomial
feit_assert_no_direct_conclusion_hypothesis Feit.F4HeckeFourierPolynomialSumsR32.w4_second_plus_polynomial
feit_assert_no_direct_conclusion_hypothesis Feit.F4FullWeightFamilySelectionR32.selected_signed_sum
feit_assert_no_direct_conclusion_hypothesis Feit.F4FullWeightFamilySelectionR32.trace_to_rational_evaluations
feit_assert_no_direct_conclusion_hypothesis Feit.F4FullWeightFamilySelectionR32.selected_signed_degree_eq
feit_assert_no_direct_conclusion_hypothesis Feit.F4NativePolynomialFamilySelectionR32.minus_selected_data
feit_assert_no_direct_conclusion_hypothesis Feit.F4NativePolynomialFamilySelectionR32.first_plus_selected_data
feit_assert_no_direct_conclusion_hypothesis Feit.F4NativePolynomialFamilySelectionR32.second_plus_selected_data
run_cmd do
  let declaration := `Feit.F4FullWeightFamilySelectionR32.selected_signed_degree_eq
  unless declaration.toString == "Feit.F4FullWeightFamilySelectionR32.selected_signed_degree_eq" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4NativePolynomialFamilySelectionR32.minus_selected_data
  unless declaration.toString == "Feit.F4NativePolynomialFamilySelectionR32.minus_selected_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4NativePolynomialFamilySelectionR32.first_plus_selected_data
  unless declaration.toString == "Feit.F4NativePolynomialFamilySelectionR32.first_plus_selected_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4NativePolynomialFamilySelectionR32.second_plus_selected_data
  unless declaration.toString == "Feit.F4NativePolynomialFamilySelectionR32.second_plus_selected_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4RationalCompletedLocalReturnsR32.original_joined_local_returns
  unless declaration.toString == "Feit.F4RationalCompletedLocalReturnsR32.original_joined_local_returns" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4NativePolynomialFamilySelectionR32.minus_selected_data
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Exists 2 do
        throwError "Expected outer existential on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      withOptions (fun options => ((((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true).setBool `pp.deepTerms true)) do
        logInfo m!"FEIT_EXISTENTIAL_DOMAIN {declaration}: {domain}"
run_cmd do
  let declaration := `Feit.F4NativePolynomialFamilySelectionR32.first_plus_selected_data
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Exists 2 do
        throwError "Expected outer existential on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      withOptions (fun options => ((((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true).setBool `pp.deepTerms true)) do
        logInfo m!"FEIT_EXISTENTIAL_DOMAIN {declaration}: {domain}"
run_cmd do
  let declaration := `Feit.F4NativePolynomialFamilySelectionR32.second_plus_selected_data
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Exists 2 do
        throwError "Expected outer existential on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      withOptions (fun options => ((((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true).setBool `pp.deepTerms true)) do
        logInfo m!"FEIT_EXISTENTIAL_DOMAIN {declaration}: {domain}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4FullWeightFamilySelectionR32.FullData"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4FullWeightFamilySelectionR32.FullData
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4FullWeightFamilySelectionR32.FullData"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4FullWeightFamilySelectionR32.selectedData"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4FullWeightFamilySelectionR32.selectedData
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4FullWeightFamilySelectionR32.selectedData"
run_cmd do
  let declaration := `Feit.F4FullWeightFamilySelectionR32.FullData.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => ((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.F4RationalGradedFamilyR31.character_subgroup
feit_assert_only_standard_axioms Feit.F4RationalGradedFamilyR31.character_return
feit_assert_only_standard_axioms Feit.F4RationalGradedFamilyR31.exists_virtual_family
feit_assert_only_standard_axioms Feit.F4RationalGradedFamilyR31.exists_extension
feit_assert_only_standard_axioms Feit.F4RationalOddTwistR31.exists_extension
feit_assert_only_standard_axioms Feit.F4RationalCuspidalGlobalR31.Internal.exists_original_returns
feit_assert_only_standard_axioms Feit.F4RationalCuspidalGlobalR31.exists_original_returns
feit_assert_only_standard_axioms Feit.F4RationalOriginalLocalJoinR31.exists_extension
feit_assert_only_standard_axioms Feit.F4RationalScalarLinesR32.minus_scalar_data
feit_assert_only_standard_axioms Feit.F4RationalScalarLinesR32.plus_scalar_data
feit_assert_only_standard_axioms Feit.F4RationalLocalScalarJoinR32.exists_extension
feit_assert_only_standard_axioms Feit.F4RationalCompletedLocalReturnsR32.internal_joined_local_returns
feit_assert_only_standard_axioms Feit.F4RationalCuspidalMatchedR31.positive_matched
feit_assert_only_standard_axioms Feit.F4RationalCuspidalMatchedR31.negative_matched
feit_assert_only_standard_axioms Feit.PositiveDivisiblePolynomialExtractionR31.eq_of_positive_divisible_evaluations
feit_assert_only_standard_axioms Feit.PositiveDivisiblePolynomialExtractionR31.coeff_eq_of_positive_divisible_evaluations
feit_assert_only_standard_axioms Feit.FiniteLaurentCoefficientExtractionR32.shift_nonneg
feit_assert_only_standard_axioms Feit.FiniteLaurentCoefficientExtractionR32.shifted_eval
feit_assert_only_standard_axioms Feit.FiniteLaurentCoefficientExtractionR32.shifted_coeff
feit_assert_only_standard_axioms Feit.FiniteLaurentCoefficientExtractionR32.coeff_eq_of_laurent_evaluations
feit_assert_only_standard_axioms Feit.F4HeckeFourierPolynomialSumsR32.w8_minus_polynomial
feit_assert_only_standard_axioms Feit.F4HeckeFourierPolynomialSumsR32.w4_first_plus_polynomial
feit_assert_only_standard_axioms Feit.F4HeckeFourierPolynomialSumsR32.w4_second_plus_polynomial
feit_assert_only_standard_axioms Feit.F4FullWeightFamilySelectionR32.selected_signed_sum
feit_assert_only_standard_axioms Feit.F4FullWeightFamilySelectionR32.trace_to_rational_evaluations
feit_assert_only_standard_axioms Feit.F4FullWeightFamilySelectionR32.selected_signed_degree_eq
feit_assert_only_standard_axioms Feit.F4NativePolynomialFamilySelectionR32.minus_selected_data
feit_assert_only_standard_axioms Feit.F4NativePolynomialFamilySelectionR32.first_plus_selected_data
feit_assert_only_standard_axioms Feit.F4NativePolynomialFamilySelectionR32.second_plus_selected_data
feit_assert_only_standard_axioms Feit.F4RationalGradedFamilyR31.Data
feit_assert_only_standard_axioms Feit.F4RationalGradedFamilyR31.representation
feit_assert_only_standard_axioms Feit.F4RationalCuspidalGlobalR31.Internal.Models
feit_assert_only_standard_axioms Feit.F4RationalCuspidalGlobalR31.Internal.completionCharZero
feit_assert_only_standard_axioms Feit.F4RationalCuspidalGlobalR31.Internal.closureCharZero
feit_assert_only_standard_axioms Feit.F4RationalCuspidalGlobalR31.Internal.JoinedLocalReturns
feit_assert_only_standard_axioms Feit.F4RationalCuspidalGlobalR31.Models
feit_assert_only_standard_axioms Feit.F4RationalCuspidalGlobalR31.JoinedLocalReturns
feit_assert_only_standard_axioms Feit.F4RationalLocalScalarJoinR32.eigenvalue
feit_assert_only_standard_axioms Feit.F4RationalCompletedLocalReturnsR32.localEmbedding
feit_assert_only_standard_axioms Feit.F4RationalCompletedLocalReturnsR32.original_joined_local_returns
feit_assert_only_standard_axioms Feit.F4RationalCompletedLocalReturnsR32.completionCharZero
feit_assert_only_standard_axioms Feit.F4RationalCompletedLocalReturnsR32.closureCharZero
feit_assert_only_standard_axioms Feit.FiniteLaurentCoefficientExtractionR32.shift
feit_assert_only_standard_axioms Feit.FiniteLaurentCoefficientExtractionR32.shiftedPolynomial
feit_assert_only_standard_axioms Feit.F4HeckeFourierPolynomialSumsR32.w8Values
feit_assert_only_standard_axioms Feit.F4HeckeFourierPolynomialSumsR32.w4Values
feit_assert_only_standard_axioms Feit.F4HeckeFourierPolynomialSumsR32.fourier
feit_assert_only_standard_axioms Feit.F4FullWeightFamilySelectionR32.FullData
feit_assert_only_standard_axioms Feit.F4FullWeightFamilySelectionR32.selectedData
feit_assert_module_axioms Feit.F4RationalGradedFamilyR31
feit_assert_module_axioms Feit.F4RationalOddTwistR31
feit_assert_module_axioms Feit.F4RationalCuspidalGlobalR31
feit_assert_module_axioms Feit.F4RationalOriginalLocalJoinR31
feit_assert_module_axioms Feit.F4RationalScalarLinesR32
feit_assert_module_axioms Feit.F4RationalLocalScalarJoinR32
feit_assert_module_axioms Feit.F4RationalCompletedLocalReturnsR32
feit_assert_module_axioms Feit.F4RationalCuspidalMatchedR31
feit_assert_module_axioms Feit.PositiveDivisiblePolynomialExtractionR31
feit_assert_module_axioms Feit.FiniteLaurentCoefficientExtractionR32
feit_assert_module_axioms Feit.F4HeckeFourierPolynomialSumsR32
feit_assert_module_axioms Feit.F4FullWeightFamilySelectionR32
feit_assert_module_axioms Feit.F4NativePolynomialFamilySelectionR32
