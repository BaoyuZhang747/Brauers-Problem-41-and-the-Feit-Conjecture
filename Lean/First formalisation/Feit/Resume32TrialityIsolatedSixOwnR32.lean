import Feit.AxiomGate
import Feit.RationalIsotypicDescentR32
import Feit.RationalLineInductionR32
import Feit.TrialityFourConstituentsR32
import Feit.TrialitySixRowIsolationR32
import Feit.TrialityOriginalIsolatedR32
import Feit.TrialityIsolatedConclusionR32

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.rationalValue_cast
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.rationalValue_cast" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.scalarEmbedding_injective
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.scalarEmbedding_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.scalarEmbedding_action
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.scalarEmbedding_action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.scalarEmbedding_projector
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.scalarEmbedding_projector" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.complexIntertwiner_idempotent
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.complexIntertwiner_idempotent" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.rationalIntertwiner_idempotent
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.rationalIntertwiner_idempotent" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.projector_baseChange_apply
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.projector_baseChange_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.projector_baseChange
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.projector_baseChange" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.complexification_extends
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.complexification_extends" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalLineInductionR32.rationalValue_cast
  unless declaration.toString == "Feit.RationalLineInductionR32.rationalValue_cast" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalLineInductionR32.coordinate_extension
  unless declaration.toString == "Feit.RationalLineInductionR32.coordinate_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.degree_injective
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.degree_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.literalSum_values
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.literalSum_values" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.literalSum_at
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.literalSum_at" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.literalSum_ne_zero
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.literalSum_ne_zero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.character_injective
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.character_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.unique_degree
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.unique_degree" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.constituent_field
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.constituent_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.constituent_multiplicity
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.constituent_multiplicity" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.constituent_domain_fixed
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.constituent_domain_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.row_J1_nonidentity
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.row_J1_nonidentity" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.row_J1_isolated
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.row_J1_isolated" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.nonidentity_isolated_iff
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.nonidentity_isolated_iff" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.parameter_eq_neg_one
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.parameter_eq_neg_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.s2_coordinates
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.s2_coordinates" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.isolated_class_eq_s2
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.isolated_class_eq_s2" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.unique_nonidentity_isolated
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.unique_nonidentity_isolated" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.no_nonidentity_isolated_of_char_two
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.no_nonidentity_isolated_of_char_two" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.no_nonidentity_isolated_of_even
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.no_nonidentity_isolated_of_even" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.char_ne_two_of_odd
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.char_ne_two_of_odd" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.unique_nonidentity_isolated_of_odd
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.unique_nonidentity_isolated_of_odd" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.unique_character_index_of_odd
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.unique_character_index_of_odd" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.theta_quadratic
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.theta_quadratic" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.theta_fixed
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.theta_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.ambient_total
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.ambient_total" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.ambient_rational
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.ambient_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.total_fixed
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.total_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.character_fixed
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.character_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.character_field
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.character_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.character_rational
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.character_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.normal_rational
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.normal_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.normal_multiplicity
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.normal_multiplicity" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.rationalExtension_extends
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.rationalExtension_extends" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.rationalExtension_irreducible
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.rationalExtension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.rationalExtension_character
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.rationalExtension_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.upperCharacter_inl
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.upperCharacter_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.upperCharacter_rational
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.upperCharacter_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.original_q_ge_three
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.original_q_ge_three" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.original_rational_extension_extends
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.original_rational_extension_extends" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.original_rational_extension_irreducible
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.original_rational_extension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.original_nontrivial
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.original_nontrivial" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.original_lower_field
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.original_lower_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.original_pair_coordinates
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.original_pair_coordinates" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.original_pair_upper
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.original_pair_upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.original_pair_lower
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.original_pair_lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.original_pair_alpha
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.original_pair_alpha" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.literal_degrees
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.literal_degrees" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.series_finite_card
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.series_finite_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.prescribed_character_conclusion
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.prescribed_character_conclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.odd_isolated_conclusion
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.odd_isolated_conclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.subgroupFintype
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.subgroupFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.rationalValue
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.rationalValue" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.rationalOperator
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.rationalOperator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.scalarEmbedding
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.scalarEmbedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.complexIntertwiner
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.complexIntertwiner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.rationalIntertwiner
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.rationalIntertwiner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.rationalRepresentation
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.rationalRepresentation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.complexRangeEquiv
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.complexRangeEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalIsotypicDescentR32.complexificationEquiv
  unless declaration.toString == "Feit.RationalIsotypicDescentR32.complexificationEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalLineInductionR32.rationalValue
  unless declaration.toString == "Feit.RationalLineInductionR32.rationalValue" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalLineInductionR32.rationalScalar
  unless declaration.toString == "Feit.RationalLineInductionR32.rationalScalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalLineInductionR32.rationalLine
  unless declaration.toString == "Feit.RationalLineInductionR32.rationalLine" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalLineInductionR32.subgroupFintype
  unless declaration.toString == "Feit.RationalLineInductionR32.subgroupFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalLineInductionR32.Space
  unless declaration.toString == "Feit.RationalLineInductionR32.Space" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalLineInductionR32.rationalInduction
  unless declaration.toString == "Feit.RationalLineInductionR32.rationalInduction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalLineInductionR32.complexificationEquiv
  unless declaration.toString == "Feit.RationalLineInductionR32.complexificationEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.exponent
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.exponent" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.degree
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.degree" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityFourConstituentsR32.literalSum
  unless declaration.toString == "Feit.TrialityFourConstituentsR32.literalSum" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.Row
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.Row" do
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
  let declaration := `Feit.TrialitySixRowIsolationR32.rowRank
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.rowRank" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.Geometry
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.Geometry" do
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
  let declaration := `Feit.TrialitySixRowIsolationR32.Isolated
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.Isolated" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.Parameter
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.Parameter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.Parameters
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.Parameters" do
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
  let declaration := `Feit.TrialitySixRowIsolationR32.negativeParameter
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.negativeParameter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.s2
  unless declaration.toString == "Feit.TrialitySixRowIsolationR32.s2" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.BorelData
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.BorelData" do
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
  let declaration := `Feit.TrialityOriginalIsolatedR32.theta
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.theta" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.SeriesData
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.SeriesData" do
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
  let declaration := `Feit.TrialityOriginalIsolatedR32.ambientFintype
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.ambientFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.ComplexSpace
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.ComplexSpace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.ambientRepresentation
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.ambientRepresentation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.RationalAmbientSpace
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.RationalAmbientSpace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.rationalAmbient
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.rationalAmbient" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.ambientComplexification
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.ambientComplexification" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.RationalSpace
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.RationalSpace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.rationalExtension
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.rationalExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.complexificationEquiv
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.complexificationEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.upperCharacter
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.upperCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.OriginalRationalSpace
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.OriginalRationalSpace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.originalRationalExtension
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.originalRationalExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.original_realization
  unless declaration.toString == "Feit.TrialityOriginalIsolatedR32.original_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.complexExtension
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.complexExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.originalPair
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.originalPair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.CharacterConclusion
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.CharacterConclusion" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.RationalIsotypicDescentR32, `Feit.RationalLineInductionR32, `Feit.TrialityFourConstituentsR32, `Feit.TrialitySixRowIsolationR32, `Feit.TrialityOriginalIsolatedR32, `Feit.TrialityIsolatedConclusionR32] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.RationalIsotypicDescentR32.rationalValue_cast
feit_assert_no_direct_conclusion_hypothesis Feit.RationalIsotypicDescentR32.scalarEmbedding_injective
feit_assert_no_direct_conclusion_hypothesis Feit.RationalIsotypicDescentR32.scalarEmbedding_action
feit_assert_no_direct_conclusion_hypothesis Feit.RationalIsotypicDescentR32.scalarEmbedding_projector
feit_assert_no_direct_conclusion_hypothesis Feit.RationalIsotypicDescentR32.complexIntertwiner_idempotent
feit_assert_no_direct_conclusion_hypothesis Feit.RationalIsotypicDescentR32.rationalIntertwiner_idempotent
feit_assert_no_direct_conclusion_hypothesis Feit.RationalIsotypicDescentR32.projector_baseChange_apply
feit_assert_no_direct_conclusion_hypothesis Feit.RationalIsotypicDescentR32.projector_baseChange
feit_assert_no_direct_conclusion_hypothesis Feit.RationalIsotypicDescentR32.complexification_extends
feit_assert_no_direct_conclusion_hypothesis Feit.RationalLineInductionR32.rationalValue_cast
feit_assert_no_direct_conclusion_hypothesis Feit.RationalLineInductionR32.coordinate_extension
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFourConstituentsR32.degree_injective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFourConstituentsR32.literalSum_values
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFourConstituentsR32.literalSum_at
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFourConstituentsR32.literalSum_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFourConstituentsR32.character_injective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFourConstituentsR32.unique_degree
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFourConstituentsR32.constituent_field
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFourConstituentsR32.constituent_multiplicity
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFourConstituentsR32.constituent_domain_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.row_J1_nonidentity
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.row_J1_isolated
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.nonidentity_isolated_iff
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.parameter_eq_neg_one
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.s2_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.isolated_class_eq_s2
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.unique_nonidentity_isolated
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.no_nonidentity_isolated_of_char_two
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.no_nonidentity_isolated_of_even
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.char_ne_two_of_odd
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.unique_nonidentity_isolated_of_odd
feit_assert_no_direct_conclusion_hypothesis Feit.TrialitySixRowIsolationR32.unique_character_index_of_odd
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.theta_quadratic
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.theta_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.ambient_total
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.ambient_rational
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.total_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.character_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.character_field
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.character_rational
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.normal_rational
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.normal_multiplicity
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.rationalExtension_extends
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.rationalExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.rationalExtension_character
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.upperCharacter_inl
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.upperCharacter_rational
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.original_q_ge_three
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.original_rational_extension_extends
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.original_rational_extension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.original_nontrivial
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalIsolatedR32.original_lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedConclusionR32.original_pair_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedConclusionR32.original_pair_upper
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedConclusionR32.original_pair_lower
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedConclusionR32.original_pair_alpha
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedConclusionR32.literal_degrees
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedConclusionR32.series_finite_card
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedConclusionR32.prescribed_character_conclusion
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedConclusionR32.odd_isolated_conclusion
run_cmd do
  let declaration := `Feit.TrialityIsolatedConclusionR32.odd_isolated_conclusion
  unless declaration.toString == "Feit.TrialityIsolatedConclusionR32.odd_isolated_conclusion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialitySixRowIsolationR32.Geometry"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialitySixRowIsolationR32.Geometry
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialitySixRowIsolationR32.Geometry"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialitySixRowIsolationR32.Parameters"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialitySixRowIsolationR32.Parameters
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialitySixRowIsolationR32.Parameters"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityOriginalIsolatedR32.BorelData"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityOriginalIsolatedR32.BorelData
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityOriginalIsolatedR32.BorelData"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityOriginalIsolatedR32.SeriesData"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityOriginalIsolatedR32.SeriesData
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityOriginalIsolatedR32.SeriesData"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialitySixRowIsolationR32.Isolated"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialitySixRowIsolationR32.Isolated
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialitySixRowIsolationR32.Isolated"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityIsolatedConclusionR32.CharacterConclusion"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityIsolatedConclusionR32.CharacterConclusion
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityIsolatedConclusionR32.CharacterConclusion"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityOriginalIsolatedR32.RationalSpace"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityOriginalIsolatedR32.RationalSpace
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityOriginalIsolatedR32.RationalSpace"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityOriginalIsolatedR32.rationalExtension"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityOriginalIsolatedR32.rationalExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityOriginalIsolatedR32.rationalExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityOriginalIsolatedR32.OriginalRationalSpace"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityOriginalIsolatedR32.OriginalRationalSpace
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityOriginalIsolatedR32.OriginalRationalSpace"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityOriginalIsolatedR32.originalRationalExtension"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityOriginalIsolatedR32.originalRationalExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityOriginalIsolatedR32.originalRationalExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityIsolatedConclusionR32.complexExtension"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityIsolatedConclusionR32.complexExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityIsolatedConclusionR32.complexExtension"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.Geometry.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => ((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialitySixRowIsolationR32.Parameters.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => ((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.BorelData.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => ((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityOriginalIsolatedR32.SeriesData.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => ((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.rationalValue_cast
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.scalarEmbedding_injective
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.scalarEmbedding_action
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.scalarEmbedding_projector
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.complexIntertwiner_idempotent
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.rationalIntertwiner_idempotent
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.projector_baseChange_apply
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.projector_baseChange
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.complexification_extends
feit_assert_only_standard_axioms Feit.RationalLineInductionR32.rationalValue_cast
feit_assert_only_standard_axioms Feit.RationalLineInductionR32.coordinate_extension
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.degree_injective
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.literalSum_values
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.literalSum_at
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.literalSum_ne_zero
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.character_injective
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.unique_degree
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.constituent_field
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.constituent_multiplicity
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.constituent_domain_fixed
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.row_J1_nonidentity
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.row_J1_isolated
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.nonidentity_isolated_iff
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.parameter_eq_neg_one
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.s2_coordinates
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.isolated_class_eq_s2
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.unique_nonidentity_isolated
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.no_nonidentity_isolated_of_char_two
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.no_nonidentity_isolated_of_even
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.char_ne_two_of_odd
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.unique_nonidentity_isolated_of_odd
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.unique_character_index_of_odd
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.theta_quadratic
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.theta_fixed
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.ambient_total
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.ambient_rational
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.total_fixed
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.character_fixed
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.character_field
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.character_rational
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.normal_rational
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.normal_multiplicity
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.rationalExtension_extends
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.rationalExtension_irreducible
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.rationalExtension_character
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.upperCharacter_inl
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.upperCharacter_rational
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.original_q_ge_three
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.original_rational_extension_extends
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.original_rational_extension_irreducible
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.original_nontrivial
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.original_lower_field
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.original_pair_coordinates
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.original_pair_upper
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.original_pair_lower
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.original_pair_alpha
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.literal_degrees
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.series_finite_card
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.prescribed_character_conclusion
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.odd_isolated_conclusion
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.subgroupFintype
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.rationalValue
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.rationalOperator
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.scalarEmbedding
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.complexIntertwiner
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.rationalIntertwiner
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.rationalRepresentation
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.complexRangeEquiv
feit_assert_only_standard_axioms Feit.RationalIsotypicDescentR32.complexificationEquiv
feit_assert_only_standard_axioms Feit.RationalLineInductionR32.rationalValue
feit_assert_only_standard_axioms Feit.RationalLineInductionR32.rationalScalar
feit_assert_only_standard_axioms Feit.RationalLineInductionR32.rationalLine
feit_assert_only_standard_axioms Feit.RationalLineInductionR32.subgroupFintype
feit_assert_only_standard_axioms Feit.RationalLineInductionR32.Space
feit_assert_only_standard_axioms Feit.RationalLineInductionR32.rationalInduction
feit_assert_only_standard_axioms Feit.RationalLineInductionR32.complexificationEquiv
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.exponent
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.degree
feit_assert_only_standard_axioms Feit.TrialityFourConstituentsR32.literalSum
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.Row
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.rowRank
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.Geometry
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.Isolated
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.Parameter
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.Parameters
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.negativeParameter
feit_assert_only_standard_axioms Feit.TrialitySixRowIsolationR32.s2
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.BorelData
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.theta
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.SeriesData
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.ambientFintype
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.ComplexSpace
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.ambientRepresentation
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.RationalAmbientSpace
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.rationalAmbient
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.ambientComplexification
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.RationalSpace
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.rationalExtension
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.complexificationEquiv
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.upperCharacter
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.OriginalRationalSpace
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.originalRationalExtension
feit_assert_only_standard_axioms Feit.TrialityOriginalIsolatedR32.original_realization
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.complexExtension
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.originalPair
feit_assert_only_standard_axioms Feit.TrialityIsolatedConclusionR32.CharacterConclusion
feit_assert_module_axioms Feit.RationalIsotypicDescentR32
feit_assert_module_axioms Feit.RationalLineInductionR32
feit_assert_module_axioms Feit.TrialityFourConstituentsR32
feit_assert_module_axioms Feit.TrialitySixRowIsolationR32
feit_assert_module_axioms Feit.TrialityOriginalIsolatedR32
feit_assert_module_axioms Feit.TrialityIsolatedConclusionR32
