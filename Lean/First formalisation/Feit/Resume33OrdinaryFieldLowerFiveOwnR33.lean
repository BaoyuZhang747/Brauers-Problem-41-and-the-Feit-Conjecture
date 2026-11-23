import Feit.AxiomGate
import Feit.FieldPrimeCyclicTwelveMatricesR32
import Feit.FieldCyclicTwelveLowerR32
import Feit.OrdinaryFieldMatchedPairR33
import Feit.OrdinaryFieldOriginalLowerR33
import Feit.FieldPrimeCyclicTwelveSubsystemR32

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.third_cube
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.third_cube" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.third_order
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.third_order" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_square
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_square" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_four
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_four" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_order
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_order" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_four
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_four" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_order
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_order" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_gram
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_gram" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.antiGram_square
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.antiGram_square" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_square
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_square" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_four
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_four" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_order
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_order" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_gram
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_gram" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.orthogonal_images_order_twelve
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.orthogonal_images_order_twelve" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.beta_field
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.beta_field" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.beta_original
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.beta_original" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.centralizer_eq_bot
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.centralizer_eq_bot" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.lower_lt_normal
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.lower_lt_normal" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.intersection
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.intersection" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.cover
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.cover" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.lowerCharacter_field
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.lowerCharacter_field" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.lower_trace
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.lower_trace" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.same_line_return
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.same_line_return" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.primeCycle_fixed
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.primeCycle_fixed" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.primeCycle_card
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.primeCycle_card" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.exists_same_alpha
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.exists_same_alpha" do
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
  let declaration := `Feit.OrdinaryFieldMatchedPairR33.lowerCharacter_injective
  unless declaration.toString == "Feit.OrdinaryFieldMatchedPairR33.lowerCharacter_injective" do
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
  let declaration := `Feit.OrdinaryFieldMatchedPairR33.matched_of_same_upper
  unless declaration.toString == "Feit.OrdinaryFieldMatchedPairR33.matched_of_same_upper" do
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
  let declaration := `Feit.OrdinaryFieldOriginalLowerR33.f4_prime_order_twelve
  unless declaration.toString == "Feit.OrdinaryFieldOriginalLowerR33.f4_prime_order_twelve" do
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
  let declaration := `Feit.OrdinaryFieldOriginalLowerR33.exists_original_lower_matched
  unless declaration.toString == "Feit.OrdinaryFieldOriginalLowerR33.exists_original_lower_matched" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_cube
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_cube" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_order
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_order" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_commute
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_commute" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.mem_unitarySL
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.mem_unitarySL" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_unitary
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_unitary" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_sl3
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_sl3" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.unitary_pair_order
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.unitary_pair_order" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.cubic_norm_one
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.cubic_norm_one" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_unitary_odd
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_unitary_odd" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_unitary_two
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_unitary_two" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.injective_subsystem_order_twelve
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.injective_subsystem_order_twelve" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.third
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.third" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.quarter
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.quarter" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveMatricesR32.antiGram
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveMatricesR32.antiGram" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.lower
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.lower" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.element
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.element" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.carrier
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.carrier" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.lowerEquiv
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.lowerEquiv" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.beta
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.beta" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.geometry
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.geometry" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.intersectionEquiv
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.intersectionEquiv" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.lowerCharacter
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.lowerCharacter" do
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
  let declaration := `Feit.FieldCyclicTwelveLowerR32.primeCycle
  unless declaration.toString == "Feit.FieldCyclicTwelveLowerR32.primeCycle" do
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
  let declaration := `Feit.OrdinaryFieldOriginalLowerR33.Conclusion
  unless declaration.toString == "Feit.OrdinaryFieldOriginalLowerR33.Conclusion" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.unitarySL
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.unitarySL" do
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
  let declaration := `Feit.FieldPrimeCyclicTwelveSubsystemR32.antiGramUnit
  unless declaration.toString == "Feit.FieldPrimeCyclicTwelveSubsystemR32.antiGramUnit" do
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
  for moduleName in #[`Feit.FieldPrimeCyclicTwelveMatricesR32, `Feit.FieldCyclicTwelveLowerR32, `Feit.OrdinaryFieldMatchedPairR33, `Feit.OrdinaryFieldOriginalLowerR33, `Feit.FieldPrimeCyclicTwelveSubsystemR32] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.third_cube
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.third_order
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_square
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_four
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_order
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_four
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_order
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_gram
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.antiGram_square
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_square
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_four
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_order
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_gram
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveMatricesR32.orthogonal_images_order_twelve
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.beta_field
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.beta_original
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.centralizer_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.lower_lt_normal
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.intersection
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.cover
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.lowerCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.lower_trace
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.same_line_return
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.primeCycle_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.primeCycle_card
feit_assert_no_direct_conclusion_hypothesis Feit.FieldCyclicTwelveLowerR32.exists_same_alpha
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldMatchedPairR33.lowerCharacter_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldMatchedPairR33.matched_of_same_upper
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldOriginalLowerR33.f4_prime_order_twelve
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldOriginalLowerR33.exists_original_lower_matched
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_cube
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_order
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_commute
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.mem_unitarySL
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_unitary
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_sl3
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.unitary_pair_order
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.cubic_norm_one
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_unitary_odd
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_unitary_two
feit_assert_no_direct_conclusion_hypothesis Feit.FieldPrimeCyclicTwelveSubsystemR32.injective_subsystem_order_twelve
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OrdinaryFieldOriginalLowerR33.Conclusion"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OrdinaryFieldOriginalLowerR33.Conclusion
run_cmd do
  logInfo "FEIT_BODY_END Feit.OrdinaryFieldOriginalLowerR33.Conclusion"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.FieldPrimeCyclicTwelveSubsystemR32.unitarySL"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.FieldPrimeCyclicTwelveSubsystemR32.unitarySL
run_cmd do
  logInfo "FEIT_BODY_END Feit.FieldPrimeCyclicTwelveSubsystemR32.unitarySL"
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.third_cube
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.third_order
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_square
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_four
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.quarter_order
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_four
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_order
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter_gram
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.antiGram_square
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_square
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_four
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_order
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.charTwo_gram
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.orthogonal_images_order_twelve
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.beta_field
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.beta_original
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.centralizer_eq_bot
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.lower_lt_normal
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.intersection
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.cover
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.lowerCharacter_field
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.lower_trace
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.same_line_return
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.primeCycle_fixed
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.primeCycle_card
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.exists_same_alpha
feit_assert_only_standard_axioms Feit.OrdinaryFieldMatchedPairR33.lowerCharacter_injective
feit_assert_only_standard_axioms Feit.OrdinaryFieldMatchedPairR33.matched_of_same_upper
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalLowerR33.f4_prime_order_twelve
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalLowerR33.exists_original_lower_matched
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_cube
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_order
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_commute
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.mem_unitarySL
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird_unitary
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_sl3
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.unitary_pair_order
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.cubic_norm_one
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_unitary_odd
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.exists_order_twelve_unitary_two
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.injective_subsystem_order_twelve
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.third
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.quarter
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.blockQuarter
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveMatricesR32.antiGram
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.lower
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.element
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.carrier
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.lowerEquiv
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.beta
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.geometry
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.intersectionEquiv
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.lowerCharacter
feit_assert_only_standard_axioms Feit.FieldCyclicTwelveLowerR32.primeCycle
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalLowerR33.Conclusion
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.scalarThird
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.unitarySL
feit_assert_only_standard_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32.antiGramUnit
feit_assert_module_axioms Feit.FieldPrimeCyclicTwelveMatricesR32
feit_assert_module_axioms Feit.FieldCyclicTwelveLowerR32
feit_assert_module_axioms Feit.OrdinaryFieldMatchedPairR33
feit_assert_module_axioms Feit.OrdinaryFieldOriginalLowerR33
feit_assert_module_axioms Feit.FieldPrimeCyclicTwelveSubsystemR32
