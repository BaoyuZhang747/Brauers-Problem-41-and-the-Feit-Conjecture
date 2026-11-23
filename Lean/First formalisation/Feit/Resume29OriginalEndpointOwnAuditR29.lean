import Feit.AxiomGate
import Feit.CarterOriginalOppositeCommutantR28
import Feit.OppositeIsotypicConstituentReturnR28
import Feit.CarterOppositeScalarExtensionR28
import Feit.CarterOriginalOppositeConstituentR28
import Feit.CyclicLiftOppositeMatchedPairR28
import Feit.CarterOriginalOppositeMatchedPairR29

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOriginalOppositeCommutantR28 `Feit.CarterOriginalOppositeCommutantR28.commutes_of_word_basis
  unless declaration.toString == "_private.Feit.CarterOriginalOppositeCommutantR28.0.Feit.CarterOriginalOppositeCommutantR28.commutes_of_word_basis" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalOppositeCommutantR28.full_commute
  unless declaration.toString == "Feit.CarterOriginalOppositeCommutantR28.full_commute" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalOppositeCommutantR28.range_stable
  unless declaration.toString == "Feit.CarterOriginalOppositeCommutantR28.range_stable" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OppositeIsotypicConstituentReturnR28.responseInvPair
  unless declaration.toString == "Feit.OppositeIsotypicConstituentReturnR28.responseInvPair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OppositeIsotypicConstituentReturnR28.responseInvPairSymm
  unless declaration.toString == "Feit.OppositeIsotypicConstituentReturnR28.responseInvPairSymm" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.projector_idempotent
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.projector_idempotent" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.range_occurrence
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.range_occurrence" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.restricted_commutes
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.restricted_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.projector_response
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.projector_response" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.generator_period
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.generator_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OppositeIsotypicConstituentReturnR28.exists_constituent_return
  unless declaration.toString == "Feit.OppositeIsotypicConstituentReturnR28.exists_constituent_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeScalarExtensionR28.extension_of_scalar
  unless declaration.toString == "Feit.CarterOppositeScalarExtensionR28.extension_of_scalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeScalarExtensionR28.exists_normalized_extension
  unless declaration.toString == "Feit.CarterOppositeScalarExtensionR28.exists_normalized_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalOppositeConstituentR28.responseInvPair
  unless declaration.toString == "Feit.CarterOriginalOppositeConstituentR28.responseInvPair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalOppositeConstituentR28.responseInvPairSymm
  unless declaration.toString == "Feit.CarterOriginalOppositeConstituentR28.responseInvPairSymm" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOriginalOppositeConstituentR28 `Feit.CarterOriginalOppositeConstituentR28.source_response
  unless declaration.toString == "_private.Feit.CarterOriginalOppositeConstituentR28.0.Feit.CarterOriginalOppositeConstituentR28.source_response" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalOppositeConstituentR28.exists_constituent
  unless declaration.toString == "Feit.CarterOriginalOppositeConstituentR28.exists_constituent" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv_value
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter_field
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter_normal
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CyclicLiftOppositeMatchedPairR28 `Feit.CyclicLiftOppositeMatchedPairR28.source_return
  unless declaration.toString == "_private.Feit.CyclicLiftOppositeMatchedPairR28.0.Feit.CyclicLiftOppositeMatchedPairR28.source_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.exists_galois_returns
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.exists_galois_returns" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.pair_alpha
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.pair_alpha" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_field
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.pair_upper_character
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.pair_upper_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_character
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalOppositeMatchedPairR29.exists_opposite_pair
  unless declaration.toString == "Feit.CarterOriginalOppositeMatchedPairR29.exists_opposite_pair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.upperCharacter
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.upperCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLiftOppositeMatchedPairR28.pair
  unless declaration.toString == "Feit.CyclicLiftOppositeMatchedPairR28.pair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalOppositeMatchedPairR29.ExtensionConclusion
  unless declaration.toString == "Feit.CarterOriginalOppositeMatchedPairR29.ExtensionConclusion" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.CarterOriginalOppositeCommutantR28, `Feit.OppositeIsotypicConstituentReturnR28, `Feit.CarterOppositeScalarExtensionR28, `Feit.CarterOriginalOppositeConstituentR28, `Feit.CyclicLiftOppositeMatchedPairR28, `Feit.CarterOriginalOppositeMatchedPairR29] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOriginalOppositeCommutantR28 `Feit.CarterOriginalOppositeCommutantR28.commutes_of_word_basis
  unless declaration.toString == "_private.Feit.CarterOriginalOppositeCommutantR28.0.Feit.CarterOriginalOppositeCommutantR28.commutes_of_word_basis" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalOppositeCommutantR28.full_commute
feit_report_type Feit.CarterOriginalOppositeCommutantR28.full_commute
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalOppositeCommutantR28.range_stable
feit_report_type Feit.CarterOriginalOppositeCommutantR28.range_stable
feit_assert_no_direct_conclusion_hypothesis Feit.OppositeIsotypicConstituentReturnR28.responseInvPair
feit_report_type Feit.OppositeIsotypicConstituentReturnR28.responseInvPair
feit_assert_no_direct_conclusion_hypothesis Feit.OppositeIsotypicConstituentReturnR28.responseInvPairSymm
feit_report_type Feit.OppositeIsotypicConstituentReturnR28.responseInvPairSymm
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.projector_idempotent
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.projector_idempotent" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.range_occurrence
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.range_occurrence" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.restricted_commutes
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.restricted_commutes" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.projector_response
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.projector_response" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.generator_period
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.generator_period" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.OppositeIsotypicConstituentReturnR28.exists_constituent_return
feit_report_type Feit.OppositeIsotypicConstituentReturnR28.exists_constituent_return
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeScalarExtensionR28.extension_of_scalar
feit_report_type Feit.CarterOppositeScalarExtensionR28.extension_of_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeScalarExtensionR28.exists_normalized_extension
feit_report_type Feit.CarterOppositeScalarExtensionR28.exists_normalized_extension
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalOppositeConstituentR28.responseInvPair
feit_report_type Feit.CarterOriginalOppositeConstituentR28.responseInvPair
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalOppositeConstituentR28.responseInvPairSymm
feit_report_type Feit.CarterOriginalOppositeConstituentR28.responseInvPairSymm
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOriginalOppositeConstituentR28 `Feit.CarterOriginalOppositeConstituentR28.source_response
  unless declaration.toString == "_private.Feit.CarterOriginalOppositeConstituentR28.0.Feit.CarterOriginalOppositeConstituentR28.source_response" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalOppositeConstituentR28.exists_constituent
feit_report_type Feit.CarterOriginalOppositeConstituentR28.exists_constituent
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv_value
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv_value
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter_field
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter_normal
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter_normal
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CyclicLiftOppositeMatchedPairR28 `Feit.CyclicLiftOppositeMatchedPairR28.source_return
  unless declaration.toString == "_private.Feit.CyclicLiftOppositeMatchedPairR28.0.Feit.CyclicLiftOppositeMatchedPairR28.source_return" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftOppositeMatchedPairR28.exists_galois_returns
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.exists_galois_returns
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftOppositeMatchedPairR28.pair_alpha
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.pair_alpha
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_field
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftOppositeMatchedPairR28.pair_upper_character
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.pair_upper_character
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_character
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_character
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalOppositeMatchedPairR29.exists_opposite_pair
feit_report_type Feit.CarterOriginalOppositeMatchedPairR29.exists_opposite_pair
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.upperCharacter
feit_report_type Feit.CyclicLiftOppositeMatchedPairR28.pair
feit_report_type Feit.CarterOriginalOppositeMatchedPairR29.ExtensionConclusion
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLiftOppositeMatchedPairR28.upperCharacter"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLiftOppositeMatchedPairR28.upperCharacter
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLiftOppositeMatchedPairR28.upperCharacter"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLiftOppositeMatchedPairR28.pair"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLiftOppositeMatchedPairR28.pair
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLiftOppositeMatchedPairR28.pair"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalOppositeMatchedPairR29.ExtensionConclusion"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalOppositeMatchedPairR29.ExtensionConclusion
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalOppositeMatchedPairR29.ExtensionConclusion"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOriginalOppositeCommutantR28 `Feit.CarterOriginalOppositeCommutantR28.commutes_of_word_basis
  unless declaration.toString == "_private.Feit.CarterOriginalOppositeCommutantR28.0.Feit.CarterOriginalOppositeCommutantR28.commutes_of_word_basis" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterOriginalOppositeCommutantR28.full_commute
feit_assert_only_standard_axioms Feit.CarterOriginalOppositeCommutantR28.range_stable
feit_assert_only_standard_axioms Feit.OppositeIsotypicConstituentReturnR28.responseInvPair
feit_assert_only_standard_axioms Feit.OppositeIsotypicConstituentReturnR28.responseInvPairSymm
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.projector_idempotent
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.projector_idempotent" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.range_occurrence
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.range_occurrence" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.restricted_commutes
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.restricted_commutes" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.projector_response
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.projector_response" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OppositeIsotypicConstituentReturnR28 `Feit.OppositeIsotypicConstituentReturnR28.generator_period
  unless declaration.toString == "_private.Feit.OppositeIsotypicConstituentReturnR28.0.Feit.OppositeIsotypicConstituentReturnR28.generator_period" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.OppositeIsotypicConstituentReturnR28.exists_constituent_return
feit_assert_only_standard_axioms Feit.CarterOppositeScalarExtensionR28.extension_of_scalar
feit_assert_only_standard_axioms Feit.CarterOppositeScalarExtensionR28.exists_normalized_extension
feit_assert_only_standard_axioms Feit.CarterOriginalOppositeConstituentR28.responseInvPair
feit_assert_only_standard_axioms Feit.CarterOriginalOppositeConstituentR28.responseInvPairSymm
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOriginalOppositeConstituentR28 `Feit.CarterOriginalOppositeConstituentR28.source_response
  unless declaration.toString == "_private.Feit.CarterOriginalOppositeConstituentR28.0.Feit.CarterOriginalOppositeConstituentR28.source_response" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterOriginalOppositeConstituentR28.exists_constituent
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv_value
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter_field
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter_normal
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CyclicLiftOppositeMatchedPairR28 `Feit.CyclicLiftOppositeMatchedPairR28.source_return
  unless declaration.toString == "_private.Feit.CyclicLiftOppositeMatchedPairR28.0.Feit.CyclicLiftOppositeMatchedPairR28.source_return" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.exists_galois_returns
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.pair_alpha
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_field
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.pair_upper_character
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.pair_lower_character
feit_assert_only_standard_axioms Feit.CarterOriginalOppositeMatchedPairR29.exists_opposite_pair
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.normalLeviEquiv
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.normalCharacter
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.lowerCharacter
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.upperCharacter
feit_assert_only_standard_axioms Feit.CyclicLiftOppositeMatchedPairR28.pair
feit_assert_only_standard_axioms Feit.CarterOriginalOppositeMatchedPairR29.ExtensionConclusion
feit_assert_module_axioms Feit.CarterOriginalOppositeCommutantR28
feit_assert_module_axioms Feit.OppositeIsotypicConstituentReturnR28
feit_assert_module_axioms Feit.CarterOppositeScalarExtensionR28
feit_assert_module_axioms Feit.CarterOriginalOppositeConstituentR28
feit_assert_module_axioms Feit.CyclicLiftOppositeMatchedPairR28
feit_assert_module_axioms Feit.CarterOriginalOppositeMatchedPairR29
