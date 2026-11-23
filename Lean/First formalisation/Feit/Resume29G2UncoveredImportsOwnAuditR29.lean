import Feit.AxiomGate
import Feit.G2OriginalEqualScalarUpperR28
import Feit.G2OriginalEvenMatchedPairR28
import Feit.G2OriginalFaithfulAmbientR28
import Feit.G2OriginalFieldAmbientR28
import Feit.G2OriginalLowerGeometryR28
import Feit.G2OriginalMixedScalarUpperR28
import Feit.G2OriginalOddExistentialReturnR28
import Feit.G2OriginalOddMatchedPairR28
import Feit.G2OriginalRationalTwoMatchedPairR28
import Feit.G2OriginalScalarComplementR28
import Feit.G2OriginalScalarInertiaR28
import Feit.G2OriginalScalarMatchedPairR28
import Feit.G2OriginalScalarSwapR28

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.ambientExtension_inl
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.ambientExtension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.ambientExtension_irreducible
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.ambientExtension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.automorphismExtension_irreducible
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.automorphismExtension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.automorphismExtension_inner
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.automorphismExtension_inner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.upperCharacter_value
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.upperCharacter_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.upperCharacter_inner
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.upperCharacter_inner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.upperCharacter_rational
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.upperCharacter_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.upperCharacter_coefficient_fixed
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.upperCharacter_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.equal_character_automorphism_fixed
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.equal_character_automorphism_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEvenMatchedPairR28.upper_value
  unless declaration.toString == "Feit.G2OriginalEvenMatchedPairR28.upper_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEvenMatchedPairR28.upper_normal
  unless declaration.toString == "Feit.G2OriginalEvenMatchedPairR28.upper_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEvenMatchedPairR28.upper_galois_fixed
  unless declaration.toString == "Feit.G2OriginalEvenMatchedPairR28.upper_galois_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEvenMatchedPairR28.exists_original_even_matched
  unless declaration.toString == "Feit.G2OriginalEvenMatchedPairR28.exists_original_even_matched" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFaithfulAmbientR28.equivalence_inr
  unless declaration.toString == "Feit.G2OriginalFaithfulAmbientR28.equivalence_inr" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFaithfulAmbientR28.action_eq
  unless declaration.toString == "Feit.G2OriginalFaithfulAmbientR28.action_eq" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFaithfulAmbientR28.centralizer_eq_bot
  unless declaration.toString == "Feit.G2OriginalFaithfulAmbientR28.centralizer_eq_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFaithfulAmbientR28.action_image
  unless declaration.toString == "Feit.G2OriginalFaithfulAmbientR28.action_image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFieldAmbientR28.action_square
  unless declaration.toString == "Feit.G2OriginalFieldAmbientR28.action_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFieldAmbientR28.centralizer_eq_bot
  unless declaration.toString == "Feit.G2OriginalFieldAmbientR28.centralizer_eq_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFieldAmbientR28.action_image
  unless declaration.toString == "Feit.G2OriginalFieldAmbientR28.action_image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.carrier_cover
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.carrier_cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.odd_intersection
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.odd_intersection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.odd_geometry
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.odd_geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.oddAlpha_field
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.oddAlpha_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.odd_lower_trace
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.odd_lower_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.trivial_intersection
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.trivial_intersection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.trivial_geometry
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.trivial_geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.trivialAlpha_field
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.trivialAlpha_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.trivial_lower_trace
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.trivial_lower_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.ambientExtension_inl
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.ambientExtension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.ambientExtension_irreducible
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.ambientExtension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.inertiaEquiv_inl_val
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.inertiaEquiv_inl_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.normalEmbedding_val
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.normalEmbedding_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.inertiaExtension_irreducible
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.inertiaExtension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.inertiaExtension_normal
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.inertiaExtension_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.upperCharacter_value
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.upperCharacter_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.upperCharacter_normal
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.upperCharacter_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.upperCharacter_rational
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.upperCharacter_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.upperCharacter_coefficient_fixed
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.upperCharacter_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddExistentialReturnR28.oddReturnProperties_proof
  unless declaration.toString == "Feit.G2OriginalOddExistentialReturnR28.oddReturnProperties_proof" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddExistentialReturnR28.exists_original_odd_return
  unless declaration.toString == "Feit.G2OriginalOddExistentialReturnR28.exists_original_odd_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddMatchedPairR28.linearIrr_value
  unless declaration.toString == "Feit.G2OriginalOddMatchedPairR28.linearIrr_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddMatchedPairR28.linear_galois_twist
  unless declaration.toString == "Feit.G2OriginalOddMatchedPairR28.linear_galois_twist" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddMatchedPairR28.upper_value
  unless declaration.toString == "Feit.G2OriginalOddMatchedPairR28.upper_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddMatchedPairR28.upper_normal
  unless declaration.toString == "Feit.G2OriginalOddMatchedPairR28.upper_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddMatchedPairR28.upper_galois_return
  unless declaration.toString == "Feit.G2OriginalOddMatchedPairR28.upper_galois_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddMatchedPairR28.matched_of_same_line
  unless declaration.toString == "Feit.G2OriginalOddMatchedPairR28.matched_of_same_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddMatchedPairR28.exists_original_odd_matched
  unless declaration.toString == "Feit.G2OriginalOddMatchedPairR28.exists_original_odd_matched" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.chosenRoot_rational
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.chosenRoot_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.chosenRoot_fixed
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.chosenRoot_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.returnLine_one
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.returnLine_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.upper_fixed
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.upper_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_value
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_inl
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_galois_fixed
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_galois_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.two_inertia
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.two_inertia" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.rational_lower_field
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.rational_lower_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarComplementR28.normal_inf_outer
  unless declaration.toString == "Feit.G2OriginalScalarComplementR28.normal_inf_outer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarComplementR28.factor
  unless declaration.toString == "Feit.G2OriginalScalarComplementR28.factor" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarComplementR28.normal_ne_bot
  unless declaration.toString == "Feit.G2OriginalScalarComplementR28.normal_ne_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarComplementR28.lower_proper
  unless declaration.toString == "Feit.G2OriginalScalarComplementR28.lower_proper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarComplementR28.original_nontrivial
  unless declaration.toString == "Feit.G2OriginalScalarComplementR28.original_nontrivial" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalScalarInertiaR28 `Feit.G2OriginalScalarInertiaR28.normal_compatible
  unless declaration.toString == "_private.Feit.G2OriginalScalarInertiaR28.0.Feit.G2OriginalScalarInertiaR28.normal_compatible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalScalarInertiaR28 `Feit.G2OriginalScalarInertiaR28.generator_compatible
  unless declaration.toString == "_private.Feit.G2OriginalScalarInertiaR28.0.Feit.G2OriginalScalarInertiaR28.generator_compatible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarInertiaR28.original_label_action
  unless declaration.toString == "Feit.G2OriginalScalarInertiaR28.original_label_action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarInertiaR28.original_character_fixed_iff
  unless declaration.toString == "Feit.G2OriginalScalarInertiaR28.original_character_fixed_iff" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarInertiaR28.mixed_fixed_iff_field
  unless declaration.toString == "Feit.G2OriginalScalarInertiaR28.mixed_fixed_iff_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarInertiaR28.mixed_inertia_eq_field
  unless declaration.toString == "Feit.G2OriginalScalarInertiaR28.mixed_inertia_eq_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.trivialCharacter_value
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.trivialCharacter_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.trivialCharacter_field
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.trivialCharacter_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.rational_galois_fixed
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.rational_galois_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.realization_lower_field
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.realization_lower_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.equalUpper_inl
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.equalUpper_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.equalUpper_rational
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.equalUpper_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.equal_inertia
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.equal_inertia" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.equal_lower_field
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.equal_lower_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.mixedUpper_inl
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.mixedUpper_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.mixedUpper_rational
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.mixedUpper_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.mixed_lower_field
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.mixed_lower_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarSwapR28.range_map
  unless declaration.toString == "Feit.G2OriginalScalarSwapR28.range_map" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarSwapR28.rangeSwap_value
  unless declaration.toString == "Feit.G2OriginalScalarSwapR28.rangeSwap_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarSwapR28.rangeSwap_conjugate
  unless declaration.toString == "Feit.G2OriginalScalarSwapR28.rangeSwap_conjugate" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarSwapR28.rational_character_swap
  unless declaration.toString == "Feit.G2OriginalScalarSwapR28.rational_character_swap" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarSwapR28.original_character_swap
  unless declaration.toString == "Feit.G2OriginalScalarSwapR28.original_character_swap" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarSwapR28.exceptional_fixed_iff
  unless declaration.toString == "Feit.G2OriginalScalarSwapR28.exceptional_fixed_iff" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarSwapR28.square_fixed
  unless declaration.toString == "Feit.G2OriginalScalarSwapR28.square_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.Space
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.Space" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.ambientExtension
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.ambientExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.automorphismExtension
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.automorphismExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEqualScalarUpperR28.upperCharacter
  unless declaration.toString == "Feit.G2OriginalEqualScalarUpperR28.upperCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEvenMatchedPairR28.upper
  unless declaration.toString == "Feit.G2OriginalEvenMatchedPairR28.upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.oddIntersectionEquiv
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.oddIntersectionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.oddAlpha
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.oddAlpha" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.trivialIntersectionEquiv
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.trivialIntersectionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLowerGeometryR28.trivialAlpha
  unless declaration.toString == "Feit.G2OriginalLowerGeometryR28.trivialAlpha" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.Space
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.Space" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.ambientExtension
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.ambientExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.inertiaEquiv
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.inertiaEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.normalEmbedding
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.normalEmbedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.inertiaExtension
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.inertiaExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalMixedScalarUpperR28.upperCharacter
  unless declaration.toString == "Feit.G2OriginalMixedScalarUpperR28.upperCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddExistentialReturnR28.oddReturnProperties
  unless declaration.toString == "Feit.G2OriginalOddExistentialReturnR28.oddReturnProperties" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddMatchedPairR28.linearIrr
  unless declaration.toString == "Feit.G2OriginalOddMatchedPairR28.linearIrr" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddMatchedPairR28.upper
  unless declaration.toString == "Feit.G2OriginalOddMatchedPairR28.upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.rational_realization
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.rational_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.even_true_realization
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.even_true_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalRationalTwoMatchedPairR28.odd_false_realization
  unless declaration.toString == "Feit.G2OriginalRationalTwoMatchedPairR28.odd_false_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarComplementR28.outer
  unless declaration.toString == "Feit.G2OriginalScalarComplementR28.outer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarComplementR28.geometry
  unless declaration.toString == "Feit.G2OriginalScalarComplementR28.geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarComplementR28.equal_geometry
  unless declaration.toString == "Feit.G2OriginalScalarComplementR28.equal_geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarComplementR28.mixed_geometry
  unless declaration.toString == "Feit.G2OriginalScalarComplementR28.mixed_geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarInertiaR28.labelAction
  unless declaration.toString == "Feit.G2OriginalScalarInertiaR28.labelAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalScalarInertiaR28 `Feit.G2OriginalScalarInertiaR28.compatible
  unless declaration.toString == "_private.Feit.G2OriginalScalarInertiaR28.0.Feit.G2OriginalScalarInertiaR28.compatible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.trivialCharacter
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.trivialCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.pairOfFixed
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.pairOfFixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.pair
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.pair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.realizationOfFixed
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.realizationOfFixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.realization
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.equalUpper
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.equalUpper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.equal_realization
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.equal_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.mixedUpper
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.mixedUpper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarMatchedPairR28.mixed_realization
  unless declaration.toString == "Feit.G2OriginalScalarMatchedPairR28.mixed_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalScalarSwapR28.rangeSwap
  unless declaration.toString == "Feit.G2OriginalScalarSwapR28.rangeSwap" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.G2OriginalEqualScalarUpperR28, `Feit.G2OriginalEvenMatchedPairR28, `Feit.G2OriginalFaithfulAmbientR28, `Feit.G2OriginalFieldAmbientR28, `Feit.G2OriginalLowerGeometryR28, `Feit.G2OriginalMixedScalarUpperR28, `Feit.G2OriginalOddExistentialReturnR28, `Feit.G2OriginalOddMatchedPairR28, `Feit.G2OriginalRationalTwoMatchedPairR28, `Feit.G2OriginalScalarComplementR28, `Feit.G2OriginalScalarInertiaR28, `Feit.G2OriginalScalarMatchedPairR28, `Feit.G2OriginalScalarSwapR28] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEqualScalarUpperR28.ambientExtension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEqualScalarUpperR28.ambientExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEqualScalarUpperR28.automorphismExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEqualScalarUpperR28.automorphismExtension_inner
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEqualScalarUpperR28.upperCharacter_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEqualScalarUpperR28.upperCharacter_inner
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEqualScalarUpperR28.upperCharacter_rational
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEqualScalarUpperR28.upperCharacter_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEqualScalarUpperR28.equal_character_automorphism_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEvenMatchedPairR28.upper_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEvenMatchedPairR28.upper_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEvenMatchedPairR28.upper_galois_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEvenMatchedPairR28.exists_original_even_matched
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFaithfulAmbientR28.equivalence_inr
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFaithfulAmbientR28.action_eq
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFaithfulAmbientR28.centralizer_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFaithfulAmbientR28.action_image
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFieldAmbientR28.action_square
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFieldAmbientR28.centralizer_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFieldAmbientR28.action_image
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLowerGeometryR28.carrier_cover
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLowerGeometryR28.odd_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLowerGeometryR28.odd_geometry
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLowerGeometryR28.oddAlpha_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLowerGeometryR28.odd_lower_trace
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLowerGeometryR28.trivial_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLowerGeometryR28.trivial_geometry
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLowerGeometryR28.trivialAlpha_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLowerGeometryR28.trivial_lower_trace
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.ambientExtension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.ambientExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.inertiaEquiv_inl_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.normalEmbedding_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.inertiaExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.inertiaExtension_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.upperCharacter_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.upperCharacter_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.upperCharacter_rational
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalMixedScalarUpperR28.upperCharacter_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddExistentialReturnR28.oddReturnProperties_proof
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddExistentialReturnR28.exists_original_odd_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddMatchedPairR28.linearIrr_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddMatchedPairR28.linear_galois_twist
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddMatchedPairR28.upper_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddMatchedPairR28.upper_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddMatchedPairR28.upper_galois_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddMatchedPairR28.matched_of_same_line
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddMatchedPairR28.exists_original_odd_matched
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalRationalTwoMatchedPairR28.chosenRoot_rational
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalRationalTwoMatchedPairR28.chosenRoot_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalRationalTwoMatchedPairR28.returnLine_one
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalRationalTwoMatchedPairR28.upper_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_galois_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalRationalTwoMatchedPairR28.two_inertia
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalRationalTwoMatchedPairR28.rational_lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarComplementR28.normal_inf_outer
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarComplementR28.factor
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarComplementR28.normal_ne_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarComplementR28.lower_proper
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarComplementR28.original_nontrivial
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalScalarInertiaR28 `Feit.G2OriginalScalarInertiaR28.normal_compatible
  unless declaration.toString == "_private.Feit.G2OriginalScalarInertiaR28.0.Feit.G2OriginalScalarInertiaR28.normal_compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalScalarInertiaR28 `Feit.G2OriginalScalarInertiaR28.generator_compatible
  unless declaration.toString == "_private.Feit.G2OriginalScalarInertiaR28.0.Feit.G2OriginalScalarInertiaR28.generator_compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarInertiaR28.original_label_action
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarInertiaR28.original_character_fixed_iff
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarInertiaR28.mixed_fixed_iff_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarInertiaR28.mixed_inertia_eq_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.trivialCharacter_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.trivialCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.rational_galois_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.realization_lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.equalUpper_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.equalUpper_rational
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.equal_inertia
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.equal_lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.mixedUpper_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.mixedUpper_rational
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarMatchedPairR28.mixed_lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarSwapR28.range_map
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarSwapR28.rangeSwap_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarSwapR28.rangeSwap_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarSwapR28.rational_character_swap
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarSwapR28.original_character_swap
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarSwapR28.exceptional_fixed_iff
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalScalarSwapR28.square_fixed
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.ambientExtension_inl
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.ambientExtension_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.automorphismExtension_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.automorphismExtension_inner
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.upperCharacter_value
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.upperCharacter_inner
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.upperCharacter_rational
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.upperCharacter_coefficient_fixed
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.equal_character_automorphism_fixed
feit_assert_only_standard_axioms Feit.G2OriginalEvenMatchedPairR28.upper_value
feit_assert_only_standard_axioms Feit.G2OriginalEvenMatchedPairR28.upper_normal
feit_assert_only_standard_axioms Feit.G2OriginalEvenMatchedPairR28.upper_galois_fixed
feit_assert_only_standard_axioms Feit.G2OriginalEvenMatchedPairR28.exists_original_even_matched
feit_assert_only_standard_axioms Feit.G2OriginalFaithfulAmbientR28.equivalence_inr
feit_assert_only_standard_axioms Feit.G2OriginalFaithfulAmbientR28.action_eq
feit_assert_only_standard_axioms Feit.G2OriginalFaithfulAmbientR28.centralizer_eq_bot
feit_assert_only_standard_axioms Feit.G2OriginalFaithfulAmbientR28.action_image
feit_assert_only_standard_axioms Feit.G2OriginalFieldAmbientR28.action_square
feit_assert_only_standard_axioms Feit.G2OriginalFieldAmbientR28.centralizer_eq_bot
feit_assert_only_standard_axioms Feit.G2OriginalFieldAmbientR28.action_image
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.carrier_cover
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.odd_intersection
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.odd_geometry
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.oddAlpha_field
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.odd_lower_trace
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.trivial_intersection
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.trivial_geometry
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.trivialAlpha_field
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.trivial_lower_trace
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.ambientExtension_inl
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.ambientExtension_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.inertiaEquiv_inl_val
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.normalEmbedding_val
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.inertiaExtension_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.inertiaExtension_normal
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.upperCharacter_value
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.upperCharacter_normal
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.upperCharacter_rational
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.upperCharacter_coefficient_fixed
feit_assert_only_standard_axioms Feit.G2OriginalOddExistentialReturnR28.oddReturnProperties_proof
feit_assert_only_standard_axioms Feit.G2OriginalOddExistentialReturnR28.exists_original_odd_return
feit_assert_only_standard_axioms Feit.G2OriginalOddMatchedPairR28.linearIrr_value
feit_assert_only_standard_axioms Feit.G2OriginalOddMatchedPairR28.linear_galois_twist
feit_assert_only_standard_axioms Feit.G2OriginalOddMatchedPairR28.upper_value
feit_assert_only_standard_axioms Feit.G2OriginalOddMatchedPairR28.upper_normal
feit_assert_only_standard_axioms Feit.G2OriginalOddMatchedPairR28.upper_galois_return
feit_assert_only_standard_axioms Feit.G2OriginalOddMatchedPairR28.matched_of_same_line
feit_assert_only_standard_axioms Feit.G2OriginalOddMatchedPairR28.exists_original_odd_matched
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.chosenRoot_rational
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.chosenRoot_fixed
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.returnLine_one
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.upper_fixed
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_value
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_inl
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper_galois_fixed
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.two_inertia
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.rational_lower_field
feit_assert_only_standard_axioms Feit.G2OriginalScalarComplementR28.normal_inf_outer
feit_assert_only_standard_axioms Feit.G2OriginalScalarComplementR28.factor
feit_assert_only_standard_axioms Feit.G2OriginalScalarComplementR28.normal_ne_bot
feit_assert_only_standard_axioms Feit.G2OriginalScalarComplementR28.lower_proper
feit_assert_only_standard_axioms Feit.G2OriginalScalarComplementR28.original_nontrivial
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalScalarInertiaR28 `Feit.G2OriginalScalarInertiaR28.normal_compatible
  unless declaration.toString == "_private.Feit.G2OriginalScalarInertiaR28.0.Feit.G2OriginalScalarInertiaR28.normal_compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalScalarInertiaR28 `Feit.G2OriginalScalarInertiaR28.generator_compatible
  unless declaration.toString == "_private.Feit.G2OriginalScalarInertiaR28.0.Feit.G2OriginalScalarInertiaR28.generator_compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2OriginalScalarInertiaR28.original_label_action
feit_assert_only_standard_axioms Feit.G2OriginalScalarInertiaR28.original_character_fixed_iff
feit_assert_only_standard_axioms Feit.G2OriginalScalarInertiaR28.mixed_fixed_iff_field
feit_assert_only_standard_axioms Feit.G2OriginalScalarInertiaR28.mixed_inertia_eq_field
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.trivialCharacter_value
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.trivialCharacter_field
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.rational_galois_fixed
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.realization_lower_field
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.equalUpper_inl
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.equalUpper_rational
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.equal_inertia
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.equal_lower_field
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.mixedUpper_inl
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.mixedUpper_rational
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.mixed_lower_field
feit_assert_only_standard_axioms Feit.G2OriginalScalarSwapR28.range_map
feit_assert_only_standard_axioms Feit.G2OriginalScalarSwapR28.rangeSwap_value
feit_assert_only_standard_axioms Feit.G2OriginalScalarSwapR28.rangeSwap_conjugate
feit_assert_only_standard_axioms Feit.G2OriginalScalarSwapR28.rational_character_swap
feit_assert_only_standard_axioms Feit.G2OriginalScalarSwapR28.original_character_swap
feit_assert_only_standard_axioms Feit.G2OriginalScalarSwapR28.exceptional_fixed_iff
feit_assert_only_standard_axioms Feit.G2OriginalScalarSwapR28.square_fixed
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.Space
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.ambientExtension
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.automorphismExtension
feit_assert_only_standard_axioms Feit.G2OriginalEqualScalarUpperR28.upperCharacter
feit_assert_only_standard_axioms Feit.G2OriginalEvenMatchedPairR28.upper
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.oddIntersectionEquiv
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.oddAlpha
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.trivialIntersectionEquiv
feit_assert_only_standard_axioms Feit.G2OriginalLowerGeometryR28.trivialAlpha
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.Space
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.ambientExtension
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.inertiaEquiv
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.normalEmbedding
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.inertiaExtension
feit_assert_only_standard_axioms Feit.G2OriginalMixedScalarUpperR28.upperCharacter
feit_assert_only_standard_axioms Feit.G2OriginalOddExistentialReturnR28.oddReturnProperties
feit_assert_only_standard_axioms Feit.G2OriginalOddMatchedPairR28.linearIrr
feit_assert_only_standard_axioms Feit.G2OriginalOddMatchedPairR28.upper
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.ambientUpper
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.rational_realization
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.even_true_realization
feit_assert_only_standard_axioms Feit.G2OriginalRationalTwoMatchedPairR28.odd_false_realization
feit_assert_only_standard_axioms Feit.G2OriginalScalarComplementR28.outer
feit_assert_only_standard_axioms Feit.G2OriginalScalarComplementR28.geometry
feit_assert_only_standard_axioms Feit.G2OriginalScalarComplementR28.equal_geometry
feit_assert_only_standard_axioms Feit.G2OriginalScalarComplementR28.mixed_geometry
feit_assert_only_standard_axioms Feit.G2OriginalScalarInertiaR28.labelAction
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalScalarInertiaR28 `Feit.G2OriginalScalarInertiaR28.compatible
  unless declaration.toString == "_private.Feit.G2OriginalScalarInertiaR28.0.Feit.G2OriginalScalarInertiaR28.compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.trivialCharacter
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.pairOfFixed
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.pair
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.realizationOfFixed
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.realization
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.equalUpper
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.equal_realization
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.mixedUpper
feit_assert_only_standard_axioms Feit.G2OriginalScalarMatchedPairR28.mixed_realization
feit_assert_only_standard_axioms Feit.G2OriginalScalarSwapR28.rangeSwap
feit_assert_module_axioms Feit.G2OriginalEqualScalarUpperR28
feit_assert_module_axioms Feit.G2OriginalEvenMatchedPairR28
feit_assert_module_axioms Feit.G2OriginalFaithfulAmbientR28
feit_assert_module_axioms Feit.G2OriginalFieldAmbientR28
feit_assert_module_axioms Feit.G2OriginalLowerGeometryR28
feit_assert_module_axioms Feit.G2OriginalMixedScalarUpperR28
feit_assert_module_axioms Feit.G2OriginalOddExistentialReturnR28
feit_assert_module_axioms Feit.G2OriginalOddMatchedPairR28
feit_assert_module_axioms Feit.G2OriginalRationalTwoMatchedPairR28
feit_assert_module_axioms Feit.G2OriginalScalarComplementR28
feit_assert_module_axioms Feit.G2OriginalScalarInertiaR28
feit_assert_module_axioms Feit.G2OriginalScalarMatchedPairR28
feit_assert_module_axioms Feit.G2OriginalScalarSwapR28
