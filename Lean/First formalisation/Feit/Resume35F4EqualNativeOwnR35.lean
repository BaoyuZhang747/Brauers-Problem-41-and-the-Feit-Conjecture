import Feit.AxiomGate
import Feit.F4EqualIsolatedArithmeticR34
import Feit.F4EqualOriginalPeriodR34
import Feit.F4EqualWeylCentralizerR34
import Feit.F4EqualOriginalCoefficientsR35
import Feit.F4EqualVirtualSelectionR35
import Feit.F4EqualJoinedUpperR35
import Feit.F4EqualOriginalCharacterR35
import Feit.F4EqualFixedThreeLowerR35

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.factor_coefficients_pm_one
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.factor_coefficients_pm_one" do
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
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.pair_coefficients_pm_one
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.pair_coefficients_pm_one" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualIsolatedArithmeticR34 `Feit.F4EqualIsolatedArithmeticR34.diagonal_product_unique
  unless declaration.toString == "_private.Feit.F4EqualIsolatedArithmeticR34.0.Feit.F4EqualIsolatedArithmeticR34.diagonal_product_unique" do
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
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.split_diagonal_degree_unique
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.split_diagonal_degree_unique" do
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
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.unitary_diagonal_degree_unique
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.unitary_diagonal_degree_unique" do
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
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.split_relabelling_fixes_diagonal
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.split_relabelling_fixes_diagonal" do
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
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.unitary_relabelling_fixes_diagonal
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.unitary_relabelling_fixes_diagonal" do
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
  let declaration := `Feit.F4EqualOriginalPeriodR34.period_data
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.period_data" do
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
  let declaration := `Feit.F4EqualOriginalPeriodR34.original_period_complement
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.original_period_complement" do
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
  let declaration := `Feit.F4EqualOriginalPeriodR34.weyl_cofactor_order
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.weyl_cofactor_order" do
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
  let declaration := `Feit.F4EqualOriginalPeriodR34.twistedExchange_square
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.twistedExchange_square" do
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
  let declaration := `Feit.F4EqualOriginalPeriodR34.scaled_pair_iterate
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.scaled_pair_iterate" do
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
  let declaration := `Feit.F4EqualOriginalPeriodR34.original_torus_frobenius
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.original_torus_frobenius" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualWeylCentralizerR34 `Feit.F4EqualWeylCentralizerR34.commuting_three_permutations
  unless declaration.toString == "_private.Feit.F4EqualWeylCentralizerR34.0.Feit.F4EqualWeylCentralizerR34.commuting_three_permutations" do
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
  let declaration := `Feit.F4EqualWeylCentralizerR34.perm_three_centralizer_card
  unless declaration.toString == "Feit.F4EqualWeylCentralizerR34.perm_three_centralizer_card" do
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
  let declaration := `Feit.F4EqualWeylCentralizerR34.actual_a2_centralizer_card
  unless declaration.toString == "Feit.F4EqualWeylCentralizerR34.actual_a2_centralizer_card" do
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
  let declaration := `Feit.F4EqualWeylCentralizerR34.original_pair_centralizer_cards
  unless declaration.toString == "Feit.F4EqualWeylCentralizerR34.original_pair_centralizer_cards" do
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
  let declaration := `Feit.F4EqualOriginalCoefficientsR35.original_coefficients_pm_one
  unless declaration.toString == "Feit.F4EqualOriginalCoefficientsR35.original_coefficients_pm_one" do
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
  let declaration := `Feit.F4EqualOriginalCoefficientsR35.original_split_diagonal_label
  unless declaration.toString == "Feit.F4EqualOriginalCoefficientsR35.original_split_diagonal_label" do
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
  let declaration := `Feit.F4EqualOriginalCoefficientsR35.original_unitary_diagonal_label
  unless declaration.toString == "Feit.F4EqualOriginalCoefficientsR35.original_unitary_diagonal_label" do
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
  let declaration := `Feit.F4EqualVirtualSelectionR35.exists_fixed_extension_of_signed_pairing
  unless declaration.toString == "Feit.F4EqualVirtualSelectionR35.exists_fixed_extension_of_signed_pairing" do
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
  let declaration := `Feit.F4EqualJoinedUpperR35.exists_fixed_upper_of_signed_pairing
  unless declaration.toString == "Feit.F4EqualJoinedUpperR35.exists_fixed_upper_of_signed_pairing" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualOriginalCharacterR35 `Feit.F4EqualOriginalCharacterR35.ordered_pair_injective
  unless declaration.toString == "_private.Feit.F4EqualOriginalCharacterR35.0.Feit.F4EqualOriginalCharacterR35.ordered_pair_injective" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualOriginalCharacterR35 `Feit.F4EqualOriginalCharacterR35.normal_data_of_diagonal
  unless declaration.toString == "_private.Feit.F4EqualOriginalCharacterR35.0.Feit.F4EqualOriginalCharacterR35.normal_data_of_diagonal" do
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
  let declaration := `Feit.F4EqualOriginalCharacterR35.split_normal_data
  unless declaration.toString == "Feit.F4EqualOriginalCharacterR35.split_normal_data" do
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
  let declaration := `Feit.F4EqualOriginalCharacterR35.unitary_normal_data
  unless declaration.toString == "Feit.F4EqualOriginalCharacterR35.unitary_normal_data" do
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
  let declaration := `Feit.F4EqualFixedThreeLowerR35.matched_of_K3_upper
  unless declaration.toString == "Feit.F4EqualFixedThreeLowerR35.matched_of_K3_upper" do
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
  let declaration := `Feit.F4EqualOriginalPeriodR34.threePart
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.threePart" do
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
  let declaration := `Feit.F4EqualOriginalPeriodR34.cofactor
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.cofactor" do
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
  let declaration := `Feit.F4EqualOriginalPeriodR34.twistedExchange
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.twistedExchange" do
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
  for moduleName in #[`Feit.F4EqualIsolatedArithmeticR34, `Feit.F4EqualOriginalPeriodR34, `Feit.F4EqualWeylCentralizerR34, `Feit.F4EqualOriginalCoefficientsR35, `Feit.F4EqualVirtualSelectionR35, `Feit.F4EqualJoinedUpperR35, `Feit.F4EqualOriginalCharacterR35, `Feit.F4EqualFixedThreeLowerR35] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualIsolatedArithmeticR34.factor_coefficients_pm_one
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualIsolatedArithmeticR34.pair_coefficients_pm_one
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualIsolatedArithmeticR34 `Feit.F4EqualIsolatedArithmeticR34.diagonal_product_unique
  unless declaration.toString == "_private.Feit.F4EqualIsolatedArithmeticR34.0.Feit.F4EqualIsolatedArithmeticR34.diagonal_product_unique" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualIsolatedArithmeticR34.split_diagonal_degree_unique
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualIsolatedArithmeticR34.unitary_diagonal_degree_unique
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualIsolatedArithmeticR34.split_relabelling_fixes_diagonal
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualIsolatedArithmeticR34.unitary_relabelling_fixes_diagonal
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalPeriodR34.period_data
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalPeriodR34.original_period_complement
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalPeriodR34.weyl_cofactor_order
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalPeriodR34.twistedExchange_square
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalPeriodR34.scaled_pair_iterate
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalPeriodR34.original_torus_frobenius
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualWeylCentralizerR34 `Feit.F4EqualWeylCentralizerR34.commuting_three_permutations
  unless declaration.toString == "_private.Feit.F4EqualWeylCentralizerR34.0.Feit.F4EqualWeylCentralizerR34.commuting_three_permutations" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualWeylCentralizerR34.perm_three_centralizer_card
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualWeylCentralizerR34.actual_a2_centralizer_card
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualWeylCentralizerR34.original_pair_centralizer_cards
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalCoefficientsR35.original_coefficients_pm_one
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalCoefficientsR35.original_split_diagonal_label
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalCoefficientsR35.original_unitary_diagonal_label
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualVirtualSelectionR35.exists_fixed_extension_of_signed_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualJoinedUpperR35.exists_fixed_upper_of_signed_pairing
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualOriginalCharacterR35 `Feit.F4EqualOriginalCharacterR35.ordered_pair_injective
  unless declaration.toString == "_private.Feit.F4EqualOriginalCharacterR35.0.Feit.F4EqualOriginalCharacterR35.ordered_pair_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualOriginalCharacterR35 `Feit.F4EqualOriginalCharacterR35.normal_data_of_diagonal
  unless declaration.toString == "_private.Feit.F4EqualOriginalCharacterR35.0.Feit.F4EqualOriginalCharacterR35.normal_data_of_diagonal" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalCharacterR35.split_normal_data
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalCharacterR35.unitary_normal_data
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualFixedThreeLowerR35.matched_of_K3_upper
run_cmd do
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.factor_coefficients_pm_one
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.factor_coefficients_pm_one" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.pair_coefficients_pm_one
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.pair_coefficients_pm_one" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.split_relabelling_fixes_diagonal
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.split_relabelling_fixes_diagonal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualIsolatedArithmeticR34.unitary_relabelling_fixes_diagonal
  unless declaration.toString == "Feit.F4EqualIsolatedArithmeticR34.unitary_relabelling_fixes_diagonal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalPeriodR34.period_data
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.period_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalPeriodR34.original_period_complement
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.original_period_complement" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalPeriodR34.weyl_cofactor_order
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.weyl_cofactor_order" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalPeriodR34.original_torus_frobenius
  unless declaration.toString == "Feit.F4EqualOriginalPeriodR34.original_torus_frobenius" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualWeylCentralizerR34.actual_a2_centralizer_card
  unless declaration.toString == "Feit.F4EqualWeylCentralizerR34.actual_a2_centralizer_card" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualWeylCentralizerR34.original_pair_centralizer_cards
  unless declaration.toString == "Feit.F4EqualWeylCentralizerR34.original_pair_centralizer_cards" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalCoefficientsR35.original_coefficients_pm_one
  unless declaration.toString == "Feit.F4EqualOriginalCoefficientsR35.original_coefficients_pm_one" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalCoefficientsR35.original_split_diagonal_label
  unless declaration.toString == "Feit.F4EqualOriginalCoefficientsR35.original_split_diagonal_label" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalCoefficientsR35.original_unitary_diagonal_label
  unless declaration.toString == "Feit.F4EqualOriginalCoefficientsR35.original_unitary_diagonal_label" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualVirtualSelectionR35.exists_fixed_extension_of_signed_pairing
  unless declaration.toString == "Feit.F4EqualVirtualSelectionR35.exists_fixed_extension_of_signed_pairing" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualJoinedUpperR35.exists_fixed_upper_of_signed_pairing
  unless declaration.toString == "Feit.F4EqualJoinedUpperR35.exists_fixed_upper_of_signed_pairing" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalCharacterR35.split_normal_data
  unless declaration.toString == "Feit.F4EqualOriginalCharacterR35.split_normal_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalCharacterR35.unitary_normal_data
  unless declaration.toString == "Feit.F4EqualOriginalCharacterR35.unitary_normal_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualFixedThreeLowerR35.matched_of_K3_upper
  unless declaration.toString == "Feit.F4EqualFixedThreeLowerR35.matched_of_K3_upper" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualOriginalPeriodR34.threePart"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualOriginalPeriodR34.threePart
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualOriginalPeriodR34.threePart"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualOriginalPeriodR34.cofactor"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualOriginalPeriodR34.cofactor
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualOriginalPeriodR34.cofactor"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualOriginalPeriodR34.twistedExchange"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualOriginalPeriodR34.twistedExchange
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualOriginalPeriodR34.twistedExchange"
feit_assert_only_standard_axioms Feit.F4EqualIsolatedArithmeticR34.factor_coefficients_pm_one
feit_assert_only_standard_axioms Feit.F4EqualIsolatedArithmeticR34.pair_coefficients_pm_one
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualIsolatedArithmeticR34 `Feit.F4EqualIsolatedArithmeticR34.diagonal_product_unique
  unless declaration.toString == "_private.Feit.F4EqualIsolatedArithmeticR34.0.Feit.F4EqualIsolatedArithmeticR34.diagonal_product_unique" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4EqualIsolatedArithmeticR34.split_diagonal_degree_unique
feit_assert_only_standard_axioms Feit.F4EqualIsolatedArithmeticR34.unitary_diagonal_degree_unique
feit_assert_only_standard_axioms Feit.F4EqualIsolatedArithmeticR34.split_relabelling_fixes_diagonal
feit_assert_only_standard_axioms Feit.F4EqualIsolatedArithmeticR34.unitary_relabelling_fixes_diagonal
feit_assert_only_standard_axioms Feit.F4EqualOriginalPeriodR34.period_data
feit_assert_only_standard_axioms Feit.F4EqualOriginalPeriodR34.original_period_complement
feit_assert_only_standard_axioms Feit.F4EqualOriginalPeriodR34.weyl_cofactor_order
feit_assert_only_standard_axioms Feit.F4EqualOriginalPeriodR34.twistedExchange_square
feit_assert_only_standard_axioms Feit.F4EqualOriginalPeriodR34.scaled_pair_iterate
feit_assert_only_standard_axioms Feit.F4EqualOriginalPeriodR34.original_torus_frobenius
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualWeylCentralizerR34 `Feit.F4EqualWeylCentralizerR34.commuting_three_permutations
  unless declaration.toString == "_private.Feit.F4EqualWeylCentralizerR34.0.Feit.F4EqualWeylCentralizerR34.commuting_three_permutations" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4EqualWeylCentralizerR34.perm_three_centralizer_card
feit_assert_only_standard_axioms Feit.F4EqualWeylCentralizerR34.actual_a2_centralizer_card
feit_assert_only_standard_axioms Feit.F4EqualWeylCentralizerR34.original_pair_centralizer_cards
feit_assert_only_standard_axioms Feit.F4EqualOriginalCoefficientsR35.original_coefficients_pm_one
feit_assert_only_standard_axioms Feit.F4EqualOriginalCoefficientsR35.original_split_diagonal_label
feit_assert_only_standard_axioms Feit.F4EqualOriginalCoefficientsR35.original_unitary_diagonal_label
feit_assert_only_standard_axioms Feit.F4EqualVirtualSelectionR35.exists_fixed_extension_of_signed_pairing
feit_assert_only_standard_axioms Feit.F4EqualJoinedUpperR35.exists_fixed_upper_of_signed_pairing
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualOriginalCharacterR35 `Feit.F4EqualOriginalCharacterR35.ordered_pair_injective
  unless declaration.toString == "_private.Feit.F4EqualOriginalCharacterR35.0.Feit.F4EqualOriginalCharacterR35.ordered_pair_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualOriginalCharacterR35 `Feit.F4EqualOriginalCharacterR35.normal_data_of_diagonal
  unless declaration.toString == "_private.Feit.F4EqualOriginalCharacterR35.0.Feit.F4EqualOriginalCharacterR35.normal_data_of_diagonal" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4EqualOriginalCharacterR35.split_normal_data
feit_assert_only_standard_axioms Feit.F4EqualOriginalCharacterR35.unitary_normal_data
feit_assert_only_standard_axioms Feit.F4EqualFixedThreeLowerR35.matched_of_K3_upper
feit_assert_only_standard_axioms Feit.F4EqualOriginalPeriodR34.threePart
feit_assert_only_standard_axioms Feit.F4EqualOriginalPeriodR34.cofactor
feit_assert_only_standard_axioms Feit.F4EqualOriginalPeriodR34.twistedExchange
feit_assert_module_axioms Feit.F4EqualIsolatedArithmeticR34
feit_assert_module_axioms Feit.F4EqualOriginalPeriodR34
feit_assert_module_axioms Feit.F4EqualWeylCentralizerR34
feit_assert_module_axioms Feit.F4EqualOriginalCoefficientsR35
feit_assert_module_axioms Feit.F4EqualVirtualSelectionR35
feit_assert_module_axioms Feit.F4EqualJoinedUpperR35
feit_assert_module_axioms Feit.F4EqualOriginalCharacterR35
feit_assert_module_axioms Feit.F4EqualFixedThreeLowerR35
