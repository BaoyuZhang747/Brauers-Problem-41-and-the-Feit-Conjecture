import Feit.AxiomGate
import Feit.E7UnipotentPhaseGlobalR36
import Feit.E7PrimeCyclicTwentyFourMatricesR36
import Feit.E7CyclicTwentyFourLineR36
import Feit.E7OriginalCyclicLowerR36
import Feit.E7UnipotentOriginalR36

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.E7UnipotentPhaseGlobalR36.exists_phase_global
  unless declaration.toString == "Feit.E7UnipotentPhaseGlobalR36.exists_phase_global" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan_det
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan_det" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_square
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_square" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_fourth
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_fourth" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_pow_eight
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_pow_eight" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_order
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_order" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.commuting_images_order_twenty_four
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.commuting_images_order_twenty_four" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7CyclicTwentyFourLineR36 `Feit.E7CyclicTwentyFourLineR36.root_product
  unless declaration.toString == "_private.Feit.E7CyclicTwentyFourLineR36.0.Feit.E7CyclicTwentyFourLineR36.root_product" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7CyclicTwentyFourLineR36 `Feit.E7CyclicTwentyFourLineR36.root_eight_square
  unless declaration.toString == "_private.Feit.E7CyclicTwentyFourLineR36.0.Feit.E7CyclicTwentyFourLineR36.root_eight_square" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7CyclicTwentyFourLineR36 `Feit.E7CyclicTwentyFourLineR36.root_eight_fourth
  unless declaration.toString == "_private.Feit.E7CyclicTwentyFourLineR36.0.Feit.E7CyclicTwentyFourLineR36.root_eight_fourth" do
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
  let declaration := `Feit.E7CyclicTwentyFourLineR36.phase_pow
  unless declaration.toString == "Feit.E7CyclicTwentyFourLineR36.phase_pow" do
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
  let declaration := `Feit.E7CyclicTwentyFourLineR36.exists_prescribed_line
  unless declaration.toString == "Feit.E7CyclicTwentyFourLineR36.exists_prescribed_line" do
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
  let declaration := `Feit.E7OriginalCyclicLowerR36.original_prime_line
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.original_prime_line" do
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
  let declaration := `Feit.E7OriginalCyclicLowerR36.exists_original_lower_matched
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.exists_original_lower_matched" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7UnipotentOriginalR36 `Feit.E7UnipotentOriginalR36.exists_half_power
  unless declaration.toString == "_private.Feit.E7UnipotentOriginalR36.0.Feit.E7UnipotentOriginalR36.exists_half_power" do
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
  let declaration := `Feit.E7UnipotentOriginalR36.toral_original_conclusion
  unless declaration.toString == "Feit.E7UnipotentOriginalR36.toral_original_conclusion" do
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
  let declaration := `Feit.E7UnipotentOriginalR36.nontoral_original_conclusion
  unless declaration.toString == "Feit.E7UnipotentOriginalR36.nontoral_original_conclusion" do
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
  let declaration := `Feit.E7UnipotentOriginalR36.toral_original_from_uniform
  unless declaration.toString == "Feit.E7UnipotentOriginalR36.toral_original_from_uniform" do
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
  let declaration := `Feit.E7UnipotentOriginalR36.nontoral_original_from_uniform
  unless declaration.toString == "Feit.E7UnipotentOriginalR36.nontoral_original_from_uniform" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.fieldRing
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.fieldRing" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanSquare
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanSquare" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanFourth
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanFourth" do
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
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth" do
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
  let declaration := `Feit.E7CyclicTwentyFourLineR36.phase
  unless declaration.toString == "Feit.E7CyclicTwentyFourLineR36.phase" do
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
  let declaration := `Feit.E7CyclicTwentyFourLineR36.selectedElement
  unless declaration.toString == "Feit.E7CyclicTwentyFourLineR36.selectedElement" do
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
  let declaration := `Feit.E7OriginalCyclicLowerR36.primeGenerator
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.primeGenerator" do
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
  let declaration := `Feit.E7OriginalCyclicLowerR36.primeLower
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.primeLower" do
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
  let declaration := `Feit.E7OriginalCyclicLowerR36.Conclusion
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.Conclusion" do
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
  for moduleName in #[`Feit.E7UnipotentPhaseGlobalR36, `Feit.E7PrimeCyclicTwentyFourMatricesR36, `Feit.E7CyclicTwentyFourLineR36, `Feit.E7OriginalCyclicLowerR36, `Feit.E7UnipotentOriginalR36] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.E7UnipotentPhaseGlobalR36.exists_phase_global
feit_assert_no_direct_conclusion_hypothesis Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan_det
feit_assert_no_direct_conclusion_hypothesis Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_fourth
feit_assert_no_direct_conclusion_hypothesis Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_pow_eight
feit_assert_no_direct_conclusion_hypothesis Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_order
feit_assert_no_direct_conclusion_hypothesis Feit.E7PrimeCyclicTwentyFourMatricesR36.commuting_images_order_twenty_four
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7CyclicTwentyFourLineR36 `Feit.E7CyclicTwentyFourLineR36.root_product
  unless declaration.toString == "_private.Feit.E7CyclicTwentyFourLineR36.0.Feit.E7CyclicTwentyFourLineR36.root_product" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7CyclicTwentyFourLineR36 `Feit.E7CyclicTwentyFourLineR36.root_eight_square
  unless declaration.toString == "_private.Feit.E7CyclicTwentyFourLineR36.0.Feit.E7CyclicTwentyFourLineR36.root_eight_square" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7CyclicTwentyFourLineR36 `Feit.E7CyclicTwentyFourLineR36.root_eight_fourth
  unless declaration.toString == "_private.Feit.E7CyclicTwentyFourLineR36.0.Feit.E7CyclicTwentyFourLineR36.root_eight_fourth" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.E7CyclicTwentyFourLineR36.phase_pow
feit_assert_no_direct_conclusion_hypothesis Feit.E7CyclicTwentyFourLineR36.exists_prescribed_line
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalCyclicLowerR36.original_prime_line
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalCyclicLowerR36.exists_original_lower_matched
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7UnipotentOriginalR36 `Feit.E7UnipotentOriginalR36.exists_half_power
  unless declaration.toString == "_private.Feit.E7UnipotentOriginalR36.0.Feit.E7UnipotentOriginalR36.exists_half_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.E7UnipotentOriginalR36.toral_original_conclusion
feit_assert_no_direct_conclusion_hypothesis Feit.E7UnipotentOriginalR36.nontoral_original_conclusion
feit_assert_no_direct_conclusion_hypothesis Feit.E7UnipotentOriginalR36.toral_original_from_uniform
feit_assert_no_direct_conclusion_hypothesis Feit.E7UnipotentOriginalR36.nontoral_original_from_uniform
run_cmd do
  let declaration := `Feit.E7UnipotentPhaseGlobalR36.exists_phase_global
  unless declaration.toString == "Feit.E7UnipotentPhaseGlobalR36.exists_phase_global" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan_det
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan_det" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_square
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_square" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_fourth
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_fourth" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_pow_eight
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_pow_eight" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_order
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_order" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.commuting_images_order_twenty_four
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.commuting_images_order_twenty_four" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7CyclicTwentyFourLineR36.phase_pow
  unless declaration.toString == "Feit.E7CyclicTwentyFourLineR36.phase_pow" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7CyclicTwentyFourLineR36.exists_prescribed_line
  unless declaration.toString == "Feit.E7CyclicTwentyFourLineR36.exists_prescribed_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalCyclicLowerR36.original_prime_line
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.original_prime_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalCyclicLowerR36.exists_original_lower_matched
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.exists_original_lower_matched" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7UnipotentOriginalR36.toral_original_conclusion
  unless declaration.toString == "Feit.E7UnipotentOriginalR36.toral_original_conclusion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7UnipotentOriginalR36.nontoral_original_conclusion
  unless declaration.toString == "Feit.E7UnipotentOriginalR36.nontoral_original_conclusion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7UnipotentOriginalR36.toral_original_from_uniform
  unless declaration.toString == "Feit.E7UnipotentOriginalR36.toral_original_from_uniform" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7UnipotentOriginalR36.nontoral_original_from_uniform
  unless declaration.toString == "Feit.E7UnipotentOriginalR36.nontoral_original_from_uniform" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.fieldRing
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.fieldRing" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanSquare
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanSquare" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanFourth
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanFourth" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth
  unless declaration.toString == "Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7CyclicTwentyFourLineR36.phase
  unless declaration.toString == "Feit.E7CyclicTwentyFourLineR36.phase" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7CyclicTwentyFourLineR36.selectedElement
  unless declaration.toString == "Feit.E7CyclicTwentyFourLineR36.selectedElement" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalCyclicLowerR36.primeGenerator
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.primeGenerator" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalCyclicLowerR36.primeLower
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.primeLower" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalCyclicLowerR36.Conclusion
  unless declaration.toString == "Feit.E7OriginalCyclicLowerR36.Conclusion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7PrimeCyclicTwentyFourMatricesR36.fieldRing"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7PrimeCyclicTwentyFourMatricesR36.fieldRing
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7PrimeCyclicTwentyFourMatricesR36.fieldRing"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanSquare"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanSquare
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanSquare"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanFourth"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanFourth
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanFourth"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7CyclicTwentyFourLineR36.phase"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7CyclicTwentyFourLineR36.phase
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7CyclicTwentyFourLineR36.phase"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7CyclicTwentyFourLineR36.selectedElement"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7CyclicTwentyFourLineR36.selectedElement
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7CyclicTwentyFourLineR36.selectedElement"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OriginalCyclicLowerR36.primeGenerator"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OriginalCyclicLowerR36.primeGenerator
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OriginalCyclicLowerR36.primeGenerator"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OriginalCyclicLowerR36.primeLower"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OriginalCyclicLowerR36.primeLower
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OriginalCyclicLowerR36.primeLower"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OriginalCyclicLowerR36.Conclusion"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OriginalCyclicLowerR36.Conclusion
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OriginalCyclicLowerR36.Conclusion"
feit_assert_only_standard_axioms Feit.E7UnipotentPhaseGlobalR36.exists_phase_global
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan_det
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_square
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_fourth
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_pow_eight
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth_order
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.commuting_images_order_twenty_four
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7CyclicTwentyFourLineR36 `Feit.E7CyclicTwentyFourLineR36.root_product
  unless declaration.toString == "_private.Feit.E7CyclicTwentyFourLineR36.0.Feit.E7CyclicTwentyFourLineR36.root_product" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7CyclicTwentyFourLineR36 `Feit.E7CyclicTwentyFourLineR36.root_eight_square
  unless declaration.toString == "_private.Feit.E7CyclicTwentyFourLineR36.0.Feit.E7CyclicTwentyFourLineR36.root_eight_square" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7CyclicTwentyFourLineR36 `Feit.E7CyclicTwentyFourLineR36.root_eight_fourth
  unless declaration.toString == "_private.Feit.E7CyclicTwentyFourLineR36.0.Feit.E7CyclicTwentyFourLineR36.root_eight_fourth" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7CyclicTwentyFourLineR36.phase_pow
feit_assert_only_standard_axioms Feit.E7CyclicTwentyFourLineR36.exists_prescribed_line
feit_assert_only_standard_axioms Feit.E7OriginalCyclicLowerR36.original_prime_line
feit_assert_only_standard_axioms Feit.E7OriginalCyclicLowerR36.exists_original_lower_matched
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7UnipotentOriginalR36 `Feit.E7UnipotentOriginalR36.exists_half_power
  unless declaration.toString == "_private.Feit.E7UnipotentOriginalR36.0.Feit.E7UnipotentOriginalR36.exists_half_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7UnipotentOriginalR36.toral_original_conclusion
feit_assert_only_standard_axioms Feit.E7UnipotentOriginalR36.nontoral_original_conclusion
feit_assert_only_standard_axioms Feit.E7UnipotentOriginalR36.toral_original_from_uniform
feit_assert_only_standard_axioms Feit.E7UnipotentOriginalR36.nontoral_original_from_uniform
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.fieldRing
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.jordan
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanSquare
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.jordanFourth
feit_assert_only_standard_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36.eighth
feit_assert_only_standard_axioms Feit.E7CyclicTwentyFourLineR36.phase
feit_assert_only_standard_axioms Feit.E7CyclicTwentyFourLineR36.selectedElement
feit_assert_only_standard_axioms Feit.E7OriginalCyclicLowerR36.primeGenerator
feit_assert_only_standard_axioms Feit.E7OriginalCyclicLowerR36.primeLower
feit_assert_only_standard_axioms Feit.E7OriginalCyclicLowerR36.Conclusion
feit_assert_module_axioms Feit.E7UnipotentPhaseGlobalR36
feit_assert_module_axioms Feit.E7PrimeCyclicTwentyFourMatricesR36
feit_assert_module_axioms Feit.E7CyclicTwentyFourLineR36
feit_assert_module_axioms Feit.E7OriginalCyclicLowerR36
feit_assert_module_axioms Feit.E7UnipotentOriginalR36
