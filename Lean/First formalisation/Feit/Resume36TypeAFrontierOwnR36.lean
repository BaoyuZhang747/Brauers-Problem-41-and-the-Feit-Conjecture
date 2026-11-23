import Feit.AxiomGate
import Feit.GroupSchemeLeviExactNormNormalizationR36
import Feit.GroupSchemeLeviRegularNormalizationR36
import Feit.SourceRegularLeviRadicalActionR36
import Feit.TypeARegularCyclicQuotientR36
import Feit.SourceRegularLeviSchemeDataR36
import Feit.SourceNoGraphRegularGeneratorsR36
import Feit.TypeARegularRightOrderR36
import Feit.TypeARegularWordNormR36
import Feit.TypeARegularNormSeedR36
import Feit.SourceOrbitLeviPrimeR36

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.GroupSchemeLeviExactNormNormalizationR36 `Feit.GroupSchemeLeviExactNormNormalizationR36.norm_corrected_mul
  unless declaration.toString == "_private.Feit.GroupSchemeLeviExactNormNormalizationR36.0.Feit.GroupSchemeLeviExactNormNormalizationR36.norm_corrected_mul" do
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
  let declaration := `Feit.GroupSchemeLeviExactNormNormalizationR36.exists_exact_norm_normalization
  unless declaration.toString == "Feit.GroupSchemeLeviExactNormNormalizationR36.exists_exact_norm_normalization" do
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
  let declaration := `Feit.GroupSchemeLeviExactNormNormalizationR36.exists_original_normalization
  unless declaration.toString == "Feit.GroupSchemeLeviExactNormNormalizationR36.exists_original_normalization" do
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
  let declaration := `Feit.GroupSchemeLeviRegularNormalizationR36.exists_original_regular_normalization
  unless declaration.toString == "Feit.GroupSchemeLeviRegularNormalizationR36.exists_original_regular_normalization" do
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
  let declaration := `Feit.SourceRegularLeviRadicalActionR36.Linear.exists_radical_action
  unless declaration.toString == "Feit.SourceRegularLeviRadicalActionR36.Linear.exists_radical_action" do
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
  let declaration := `Feit.SourceRegularLeviRadicalActionR36.Unitary.exists_radical_action
  unless declaration.toString == "Feit.SourceRegularLeviRadicalActionR36.Unitary.exists_radical_action" do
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
  let declaration := `Feit.TypeARegularCyclicQuotientR36.quotient_data
  unless declaration.toString == "Feit.TypeARegularCyclicQuotientR36.quotient_data" do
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
  let declaration := `Feit.SourceRegularLeviSchemeDataR36.Linear.exists_scheme_data
  unless declaration.toString == "Feit.SourceRegularLeviSchemeDataR36.Linear.exists_scheme_data" do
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
  let declaration := `Feit.SourceRegularLeviSchemeDataR36.Unitary.exists_scheme_data
  unless declaration.toString == "Feit.SourceRegularLeviSchemeDataR36.Unitary.exists_scheme_data" do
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
  let declaration := `Feit.SourceNoGraphRegularGeneratorsR36.Linear.exists_generators_with_arithmetic
  unless declaration.toString == "Feit.SourceNoGraphRegularGeneratorsR36.Linear.exists_generators_with_arithmetic" do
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
  let declaration := `Feit.SourceNoGraphRegularGeneratorsR36.Unitary.exists_generators_with_arithmetic
  unless declaration.toString == "Feit.SourceNoGraphRegularGeneratorsR36.Unitary.exists_generators_with_arithmetic" do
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
  let declaration := `Feit.TypeARegularRightOrderR36.linear_right_order
  unless declaration.toString == "Feit.TypeARegularRightOrderR36.linear_right_order" do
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
  let declaration := `Feit.TypeARegularRightOrderR36.unitary_right_order
  unless declaration.toString == "Feit.TypeARegularRightOrderR36.unitary_right_order" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.TypeARegularWordNormR36 `Feit.TypeARegularWordNormR36.regular_power_of_norm
  unless declaration.toString == "_private.Feit.TypeARegularWordNormR36.0.Feit.TypeARegularWordNormR36.regular_power_of_norm" do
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
  let declaration := `Feit.TypeARegularWordNormR36.Linear.word_power_of_exact_norm
  unless declaration.toString == "Feit.TypeARegularWordNormR36.Linear.word_power_of_exact_norm" do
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
  let declaration := `Feit.TypeARegularWordNormR36.Unitary.word_power_of_exact_norm
  unless declaration.toString == "Feit.TypeARegularWordNormR36.Unitary.word_power_of_exact_norm" do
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
  let declaration := `Feit.TypeARegularNormSeedR36.exists_same_word_seed
  unless declaration.toString == "Feit.TypeARegularNormSeedR36.exists_same_word_seed" do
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
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Linear.source_matrix_equation
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Linear.source_matrix_equation" do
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
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord_square
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord_square" do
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
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Unitary.source_matrix_equation
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Unitary.source_matrix_equation" do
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
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord_square
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord_square" do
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
  let declaration := `Feit.SourceRegularLeviRadicalActionR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceRegularLeviRadicalActionR36.Linear.torusFintype" do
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
  let declaration := `Feit.SourceRegularLeviRadicalActionR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceRegularLeviRadicalActionR36.Unitary.torusFintype" do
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
  let declaration := `Feit.SourceRegularLeviSchemeDataR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceRegularLeviSchemeDataR36.Linear.torusFintype" do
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
  let declaration := `Feit.SourceRegularLeviSchemeDataR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceRegularLeviSchemeDataR36.Unitary.torusFintype" do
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
  let declaration := `Feit.SourceNoGraphRegularGeneratorsR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphRegularGeneratorsR36.Linear.torusFintype" do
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
  let declaration := `Feit.SourceNoGraphRegularGeneratorsR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphRegularGeneratorsR36.Unitary.torusFintype" do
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
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Linear.torusFintype" do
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
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord" do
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
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Unitary.torusFintype" do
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
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord" do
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
  for moduleName in #[`Feit.GroupSchemeLeviExactNormNormalizationR36, `Feit.GroupSchemeLeviRegularNormalizationR36, `Feit.SourceRegularLeviRadicalActionR36, `Feit.TypeARegularCyclicQuotientR36, `Feit.SourceRegularLeviSchemeDataR36, `Feit.SourceNoGraphRegularGeneratorsR36, `Feit.TypeARegularRightOrderR36, `Feit.TypeARegularWordNormR36, `Feit.TypeARegularNormSeedR36, `Feit.SourceOrbitLeviPrimeR36] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.GroupSchemeLeviExactNormNormalizationR36 `Feit.GroupSchemeLeviExactNormNormalizationR36.norm_corrected_mul
  unless declaration.toString == "_private.Feit.GroupSchemeLeviExactNormNormalizationR36.0.Feit.GroupSchemeLeviExactNormNormalizationR36.norm_corrected_mul" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.GroupSchemeLeviExactNormNormalizationR36.exists_exact_norm_normalization
feit_assert_no_direct_conclusion_hypothesis Feit.GroupSchemeLeviExactNormNormalizationR36.exists_original_normalization
feit_assert_no_direct_conclusion_hypothesis Feit.GroupSchemeLeviRegularNormalizationR36.exists_original_regular_normalization
feit_assert_no_direct_conclusion_hypothesis Feit.SourceRegularLeviRadicalActionR36.Linear.exists_radical_action
feit_assert_no_direct_conclusion_hypothesis Feit.SourceRegularLeviRadicalActionR36.Unitary.exists_radical_action
feit_assert_no_direct_conclusion_hypothesis Feit.TypeARegularCyclicQuotientR36.quotient_data
feit_assert_no_direct_conclusion_hypothesis Feit.SourceRegularLeviSchemeDataR36.Linear.exists_scheme_data
feit_assert_no_direct_conclusion_hypothesis Feit.SourceRegularLeviSchemeDataR36.Unitary.exists_scheme_data
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphRegularGeneratorsR36.Linear.exists_generators_with_arithmetic
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphRegularGeneratorsR36.Unitary.exists_generators_with_arithmetic
feit_assert_no_direct_conclusion_hypothesis Feit.TypeARegularRightOrderR36.linear_right_order
feit_assert_no_direct_conclusion_hypothesis Feit.TypeARegularRightOrderR36.unitary_right_order
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeARegularWordNormR36 `Feit.TypeARegularWordNormR36.regular_power_of_norm
  unless declaration.toString == "_private.Feit.TypeARegularWordNormR36.0.Feit.TypeARegularWordNormR36.regular_power_of_norm" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TypeARegularWordNormR36.Linear.word_power_of_exact_norm
feit_assert_no_direct_conclusion_hypothesis Feit.TypeARegularWordNormR36.Unitary.word_power_of_exact_norm
feit_assert_no_direct_conclusion_hypothesis Feit.TypeARegularNormSeedR36.exists_same_word_seed
feit_assert_no_direct_conclusion_hypothesis Feit.SourceOrbitLeviPrimeR36.Linear.source_matrix_equation
feit_assert_no_direct_conclusion_hypothesis Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord_square
feit_assert_no_direct_conclusion_hypothesis Feit.SourceOrbitLeviPrimeR36.Unitary.source_matrix_equation
feit_assert_no_direct_conclusion_hypothesis Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord_square
run_cmd do
  let declaration := `Feit.GroupSchemeLeviExactNormNormalizationR36.exists_exact_norm_normalization
  unless declaration.toString == "Feit.GroupSchemeLeviExactNormNormalizationR36.exists_exact_norm_normalization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.GroupSchemeLeviExactNormNormalizationR36.exists_original_normalization
  unless declaration.toString == "Feit.GroupSchemeLeviExactNormNormalizationR36.exists_original_normalization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.GroupSchemeLeviRegularNormalizationR36.exists_original_regular_normalization
  unless declaration.toString == "Feit.GroupSchemeLeviRegularNormalizationR36.exists_original_regular_normalization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceRegularLeviRadicalActionR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceRegularLeviRadicalActionR36.Linear.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceRegularLeviRadicalActionR36.Linear.exists_radical_action
  unless declaration.toString == "Feit.SourceRegularLeviRadicalActionR36.Linear.exists_radical_action" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceRegularLeviRadicalActionR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceRegularLeviRadicalActionR36.Unitary.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceRegularLeviRadicalActionR36.Unitary.exists_radical_action
  unless declaration.toString == "Feit.SourceRegularLeviRadicalActionR36.Unitary.exists_radical_action" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TypeARegularCyclicQuotientR36.quotient_data
  unless declaration.toString == "Feit.TypeARegularCyclicQuotientR36.quotient_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceRegularLeviSchemeDataR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceRegularLeviSchemeDataR36.Linear.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceRegularLeviSchemeDataR36.Linear.exists_scheme_data
  unless declaration.toString == "Feit.SourceRegularLeviSchemeDataR36.Linear.exists_scheme_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceRegularLeviSchemeDataR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceRegularLeviSchemeDataR36.Unitary.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceRegularLeviSchemeDataR36.Unitary.exists_scheme_data
  unless declaration.toString == "Feit.SourceRegularLeviSchemeDataR36.Unitary.exists_scheme_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceNoGraphRegularGeneratorsR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphRegularGeneratorsR36.Linear.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceNoGraphRegularGeneratorsR36.Linear.exists_generators_with_arithmetic
  unless declaration.toString == "Feit.SourceNoGraphRegularGeneratorsR36.Linear.exists_generators_with_arithmetic" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceNoGraphRegularGeneratorsR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphRegularGeneratorsR36.Unitary.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceNoGraphRegularGeneratorsR36.Unitary.exists_generators_with_arithmetic
  unless declaration.toString == "Feit.SourceNoGraphRegularGeneratorsR36.Unitary.exists_generators_with_arithmetic" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TypeARegularRightOrderR36.linear_right_order
  unless declaration.toString == "Feit.TypeARegularRightOrderR36.linear_right_order" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TypeARegularRightOrderR36.unitary_right_order
  unless declaration.toString == "Feit.TypeARegularRightOrderR36.unitary_right_order" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TypeARegularWordNormR36.Linear.word_power_of_exact_norm
  unless declaration.toString == "Feit.TypeARegularWordNormR36.Linear.word_power_of_exact_norm" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TypeARegularWordNormR36.Unitary.word_power_of_exact_norm
  unless declaration.toString == "Feit.TypeARegularWordNormR36.Unitary.word_power_of_exact_norm" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TypeARegularNormSeedR36.exists_same_word_seed
  unless declaration.toString == "Feit.TypeARegularNormSeedR36.exists_same_word_seed" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord_square
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord_square" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord_square
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord_square" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Linear.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Unitary.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord
  unless declaration.toString == "Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceRegularLeviRadicalActionR36.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceRegularLeviRadicalActionR36.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceRegularLeviRadicalActionR36.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceRegularLeviRadicalActionR36.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceRegularLeviRadicalActionR36.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceRegularLeviRadicalActionR36.Unitary.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceRegularLeviSchemeDataR36.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceRegularLeviSchemeDataR36.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceRegularLeviSchemeDataR36.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceRegularLeviSchemeDataR36.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceRegularLeviSchemeDataR36.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceRegularLeviSchemeDataR36.Unitary.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphRegularGeneratorsR36.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphRegularGeneratorsR36.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphRegularGeneratorsR36.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphRegularGeneratorsR36.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphRegularGeneratorsR36.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphRegularGeneratorsR36.Unitary.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceOrbitLeviPrimeR36.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceOrbitLeviPrimeR36.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceOrbitLeviPrimeR36.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceOrbitLeviPrimeR36.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceOrbitLeviPrimeR36.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceOrbitLeviPrimeR36.Unitary.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.GroupSchemeLeviExactNormNormalizationR36 `Feit.GroupSchemeLeviExactNormNormalizationR36.norm_corrected_mul
  unless declaration.toString == "_private.Feit.GroupSchemeLeviExactNormNormalizationR36.0.Feit.GroupSchemeLeviExactNormNormalizationR36.norm_corrected_mul" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.GroupSchemeLeviExactNormNormalizationR36.exists_exact_norm_normalization
feit_assert_only_standard_axioms Feit.GroupSchemeLeviExactNormNormalizationR36.exists_original_normalization
feit_assert_only_standard_axioms Feit.GroupSchemeLeviRegularNormalizationR36.exists_original_regular_normalization
feit_assert_only_standard_axioms Feit.SourceRegularLeviRadicalActionR36.Linear.exists_radical_action
feit_assert_only_standard_axioms Feit.SourceRegularLeviRadicalActionR36.Unitary.exists_radical_action
feit_assert_only_standard_axioms Feit.TypeARegularCyclicQuotientR36.quotient_data
feit_assert_only_standard_axioms Feit.SourceRegularLeviSchemeDataR36.Linear.exists_scheme_data
feit_assert_only_standard_axioms Feit.SourceRegularLeviSchemeDataR36.Unitary.exists_scheme_data
feit_assert_only_standard_axioms Feit.SourceNoGraphRegularGeneratorsR36.Linear.exists_generators_with_arithmetic
feit_assert_only_standard_axioms Feit.SourceNoGraphRegularGeneratorsR36.Unitary.exists_generators_with_arithmetic
feit_assert_only_standard_axioms Feit.TypeARegularRightOrderR36.linear_right_order
feit_assert_only_standard_axioms Feit.TypeARegularRightOrderR36.unitary_right_order
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TypeARegularWordNormR36 `Feit.TypeARegularWordNormR36.regular_power_of_norm
  unless declaration.toString == "_private.Feit.TypeARegularWordNormR36.0.Feit.TypeARegularWordNormR36.regular_power_of_norm" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.TypeARegularWordNormR36.Linear.word_power_of_exact_norm
feit_assert_only_standard_axioms Feit.TypeARegularWordNormR36.Unitary.word_power_of_exact_norm
feit_assert_only_standard_axioms Feit.TypeARegularNormSeedR36.exists_same_word_seed
feit_assert_only_standard_axioms Feit.SourceOrbitLeviPrimeR36.Linear.source_matrix_equation
feit_assert_only_standard_axioms Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord_square
feit_assert_only_standard_axioms Feit.SourceOrbitLeviPrimeR36.Unitary.source_matrix_equation
feit_assert_only_standard_axioms Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord_square
feit_assert_only_standard_axioms Feit.SourceRegularLeviRadicalActionR36.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceRegularLeviRadicalActionR36.Unitary.torusFintype
feit_assert_only_standard_axioms Feit.SourceRegularLeviSchemeDataR36.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceRegularLeviSchemeDataR36.Unitary.torusFintype
feit_assert_only_standard_axioms Feit.SourceNoGraphRegularGeneratorsR36.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceNoGraphRegularGeneratorsR36.Unitary.torusFintype
feit_assert_only_standard_axioms Feit.SourceOrbitLeviPrimeR36.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceOrbitLeviPrimeR36.Linear.lowerWord
feit_assert_only_standard_axioms Feit.SourceOrbitLeviPrimeR36.Unitary.torusFintype
feit_assert_only_standard_axioms Feit.SourceOrbitLeviPrimeR36.Unitary.lowerWord
feit_assert_module_axioms Feit.GroupSchemeLeviExactNormNormalizationR36
feit_assert_module_axioms Feit.GroupSchemeLeviRegularNormalizationR36
feit_assert_module_axioms Feit.SourceRegularLeviRadicalActionR36
feit_assert_module_axioms Feit.TypeARegularCyclicQuotientR36
feit_assert_module_axioms Feit.SourceRegularLeviSchemeDataR36
feit_assert_module_axioms Feit.SourceNoGraphRegularGeneratorsR36
feit_assert_module_axioms Feit.TypeARegularRightOrderR36
feit_assert_module_axioms Feit.TypeARegularWordNormR36
feit_assert_module_axioms Feit.TypeARegularNormSeedR36
feit_assert_module_axioms Feit.SourceOrbitLeviPrimeR36
