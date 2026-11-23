import Feit.AxiomGate
import Feit.SourceNoGraphComparisonCoverR36
import Feit.SourceNoGraphFiberDataR36
import Feit.SourceNoGraphConstantActionR36

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.SourceNoGraphComparisonCoverR36.exists_cover_of_bdr_projection
  unless declaration.toString == "Feit.SourceNoGraphComparisonCoverR36.exists_cover_of_bdr_projection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Linear.specialNormal
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Linear.specialNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Linear.exists_same_word_fiber_data
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Linear.exists_same_word_fiber_data" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Unitary.specialNormal
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Unitary.specialNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphFiberDataR36 `Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_translation
  unless declaration.toString == "_private.Feit.SourceNoGraphFiberDataR36.0.Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_translation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphFiberDataR36 `Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_end
  unless declaration.toString == "_private.Feit.SourceNoGraphFiberDataR36.0.Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_end" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Unitary.exists_same_word_fiber_data
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Unitary.exists_same_word_fiber_data" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.overFiniteLimits
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.groupFiniteLimits
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.specialNormal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.specialNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.lower_to_normal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.lower_to_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.centralizer_le_stabilizer
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.centralizer_le_stabilizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.original_normal_eq
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.original_normal_eq" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.diagonal_identity
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.diagonal_identity" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.original_normal_on_lift
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.original_normal_on_lift" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.original_normal_trace
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.original_normal_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.specialNormal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.specialNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.lower_to_normal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.lower_to_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.centralizer_le_stabilizer
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.centralizer_le_stabilizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_eq
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_eq" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.diagonal_identity
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.diagonal_identity" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_on_lift
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_on_lift" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_trace
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Linear.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Unitary.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphConstantActionR36 `Feit.SourceNoGraphConstantActionR36.originalTranslation
  unless declaration.toString == "_private.Feit.SourceNoGraphConstantActionR36.0.Feit.SourceNoGraphConstantActionR36.originalTranslation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.lowerEquiv
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.lowerEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.ambientInclusion
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.ambientInclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.fullAction
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.fullAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.restrictedAction
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.restrictedAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.originalNormal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.originalNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.lowerEquiv
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.lowerEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.ambientInclusion
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.ambientInclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.fullAction
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.fullAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.restrictedAction
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.restrictedAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.originalNormal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.originalNormal" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.SourceNoGraphComparisonCoverR36, `Feit.SourceNoGraphFiberDataR36, `Feit.SourceNoGraphConstantActionR36] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphComparisonCoverR36.exists_cover_of_bdr_projection
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphFiberDataR36.Linear.specialNormal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphFiberDataR36.Linear.exists_same_word_fiber_data
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphFiberDataR36.Unitary.specialNormal
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphFiberDataR36 `Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_translation
  unless declaration.toString == "_private.Feit.SourceNoGraphFiberDataR36.0.Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_translation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphFiberDataR36 `Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_end
  unless declaration.toString == "_private.Feit.SourceNoGraphFiberDataR36.0.Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_end" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphFiberDataR36.Unitary.exists_same_word_fiber_data
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Linear.specialNormal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Linear.lower_to_normal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Linear.centralizer_le_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Linear.original_normal_eq
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Linear.diagonal_identity
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Linear.original_normal_on_lift
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Linear.original_normal_trace
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Unitary.specialNormal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Unitary.lower_to_normal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Unitary.centralizer_le_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_eq
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Unitary.diagonal_identity
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_on_lift
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_trace
run_cmd do
  let declaration := `Feit.SourceNoGraphComparisonCoverR36.exists_cover_of_bdr_projection
  unless declaration.toString == "Feit.SourceNoGraphComparisonCoverR36.exists_cover_of_bdr_projection" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Linear.specialNormal
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Linear.specialNormal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Linear.exists_same_word_fiber_data
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Linear.exists_same_word_fiber_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Unitary.specialNormal
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Unitary.specialNormal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphFiberDataR36.Unitary.exists_same_word_fiber_data
  unless declaration.toString == "Feit.SourceNoGraphFiberDataR36.Unitary.exists_same_word_fiber_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.overFiniteLimits
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.overFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.groupFiniteLimits
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.groupFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.specialNormal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.specialNormal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.lowerEquiv
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.lowerEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.ambientInclusion
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.ambientInclusion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.fullAction
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.fullAction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.restrictedAction
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.restrictedAction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.originalNormal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.originalNormal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.original_normal_eq
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.original_normal_eq" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.diagonal_identity
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.diagonal_identity" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.original_normal_on_lift
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.original_normal_on_lift" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Linear.original_normal_trace
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Linear.original_normal_trace" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.specialNormal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.specialNormal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.lowerEquiv
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.lowerEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.ambientInclusion
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.ambientInclusion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.fullAction
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.fullAction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.restrictedAction
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.restrictedAction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.originalNormal
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.originalNormal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_eq
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_eq" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.diagonal_identity
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.diagonal_identity" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_on_lift
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_on_lift" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_trace
  unless declaration.toString == "Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_trace" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphConstantActionR36 `Feit.SourceNoGraphConstantActionR36.originalTranslation
  unless declaration.toString == "_private.Feit.SourceNoGraphConstantActionR36.0.Feit.SourceNoGraphConstantActionR36.originalTranslation" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphFiberDataR36.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphFiberDataR36.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphFiberDataR36.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphFiberDataR36.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphFiberDataR36.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphFiberDataR36.Unitary.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Linear.lowerEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Linear.lowerEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Linear.lowerEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Linear.ambientInclusion"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Linear.ambientInclusion
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Linear.ambientInclusion"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Linear.fullAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Linear.fullAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Linear.fullAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Linear.restrictedAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Linear.restrictedAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Linear.restrictedAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Linear.originalNormal"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Linear.originalNormal
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Linear.originalNormal"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Unitary.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Unitary.lowerEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Unitary.lowerEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Unitary.lowerEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Unitary.ambientInclusion"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Unitary.ambientInclusion
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Unitary.ambientInclusion"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Unitary.fullAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Unitary.fullAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Unitary.fullAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Unitary.restrictedAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Unitary.restrictedAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Unitary.restrictedAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphConstantActionR36.Unitary.originalNormal"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphConstantActionR36.Unitary.originalNormal
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphConstantActionR36.Unitary.originalNormal"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.SourceNoGraphConstantActionR36.0.Feit.SourceNoGraphConstantActionR36.originalTranslation"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphConstantActionR36 `Feit.SourceNoGraphConstantActionR36.originalTranslation
  unless declaration.toString == "_private.Feit.SourceNoGraphConstantActionR36.0.Feit.SourceNoGraphConstantActionR36.originalTranslation" do
    throwError "Exact private body name mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing private body declaration"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand
    (← `(set_option pp.deepTerms true in
          set_option pp.explicit false in
          set_option pp.fullNames true in
          set_option pp.funBinderTypes true in
          set_option pp.proofs false in
          set_option pp.all false in
          #print $target))
run_cmd do
  logInfo "FEIT_BODY_END _private.Feit.SourceNoGraphConstantActionR36.0.Feit.SourceNoGraphConstantActionR36.originalTranslation"
feit_assert_only_standard_axioms Feit.SourceNoGraphComparisonCoverR36.exists_cover_of_bdr_projection
feit_assert_only_standard_axioms Feit.SourceNoGraphFiberDataR36.Linear.specialNormal
feit_assert_only_standard_axioms Feit.SourceNoGraphFiberDataR36.Linear.exists_same_word_fiber_data
feit_assert_only_standard_axioms Feit.SourceNoGraphFiberDataR36.Unitary.specialNormal
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphFiberDataR36 `Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_translation
  unless declaration.toString == "_private.Feit.SourceNoGraphFiberDataR36.0.Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_translation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphFiberDataR36 `Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_end
  unless declaration.toString == "_private.Feit.SourceNoGraphFiberDataR36.0.Feit.SourceNoGraphFiberDataR36.Unitary.original_inner_end" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.SourceNoGraphFiberDataR36.Unitary.exists_same_word_fiber_data
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.overFiniteLimits
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.groupFiniteLimits
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.specialNormal
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.lower_to_normal
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.centralizer_le_stabilizer
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.original_normal_eq
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.diagonal_identity
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.original_normal_on_lift
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.original_normal_trace
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.specialNormal
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.lower_to_normal
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.centralizer_le_stabilizer
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_eq
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.diagonal_identity
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_on_lift
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.original_normal_trace
feit_assert_only_standard_axioms Feit.SourceNoGraphFiberDataR36.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceNoGraphFiberDataR36.Unitary.torusFintype
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphConstantActionR36 `Feit.SourceNoGraphConstantActionR36.originalTranslation
  unless declaration.toString == "_private.Feit.SourceNoGraphConstantActionR36.0.Feit.SourceNoGraphConstantActionR36.originalTranslation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.lowerEquiv
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.ambientInclusion
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.fullAction
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.restrictedAction
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Linear.originalNormal
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.torusFintype
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.lowerEquiv
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.ambientInclusion
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.fullAction
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.restrictedAction
feit_assert_only_standard_axioms Feit.SourceNoGraphConstantActionR36.Unitary.originalNormal
feit_assert_module_axioms Feit.SourceNoGraphComparisonCoverR36
feit_assert_module_axioms Feit.SourceNoGraphFiberDataR36
feit_assert_module_axioms Feit.SourceNoGraphConstantActionR36
