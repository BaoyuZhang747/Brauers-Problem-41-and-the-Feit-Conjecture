import Feit.AxiomGate
import Feit.CyclicJoiningPrescribedReturnsR31
import Feit.F4RationalGradedPullbackR31
import Feit.F4RationalCuspidalLowerR31
import Feit.F4RationalCuspidalScalarsR31
import Feit.F4CyclicPrimaryFactorsR31
import Feit.F4CyclicPreimageGeneratorR31
import Feit.F4RationalNormalizedPieceR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CyclicJoiningPrescribedReturnsR31.exists_extension
  unless declaration.toString == "Feit.CyclicJoiningPrescribedReturnsR31.exists_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.forward_power
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.forward_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.forwardUnit_val
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.forwardUnit_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.inverseOperator_power
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.inverseOperator_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.inverseOperator_covariance
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.inverseOperator_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalLowerR31.original_eighth_line
  unless declaration.toString == "Feit.F4RationalCuspidalLowerR31.original_eighth_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalLowerR31 `Feit.F4RationalCuspidalLowerR31.minus_lower_over_points
  unless declaration.toString == "_private.Feit.F4RationalCuspidalLowerR31.0.Feit.F4RationalCuspidalLowerR31.minus_lower_over_points" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalLowerR31.exists_original_minus_lower
  unless declaration.toString == "Feit.F4RationalCuspidalLowerR31.exists_original_minus_lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalScalarsR31.plus_power
  unless declaration.toString == "Feit.F4RationalCuspidalScalarsR31.plus_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalScalarsR31.minus_power
  unless declaration.toString == "Feit.F4RationalCuspidalScalarsR31.minus_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalScalarsR31.minus_ratio
  unless declaration.toString == "Feit.F4RationalCuspidalScalarsR31.minus_ratio" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalScalarsR31.odd_twist_power
  unless declaration.toString == "Feit.F4RationalCuspidalScalarsR31.odd_twist_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalScalarsR31.odd_twist_ratio
  unless declaration.toString == "Feit.F4RationalCuspidalScalarsR31.odd_twist_ratio" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.factor_order
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.factor_order" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.two_order
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.two_order" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.odd_order
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.odd_order" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.two_card
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.two_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.odd_card
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.odd_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.factors_complement
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.factors_complement" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.original_factors
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.original_factors" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.original_two_power
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.original_two_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPreimageGeneratorR31.outerLift_val
  unless declaration.toString == "Feit.F4CyclicPreimageGeneratorR31.outerLift_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_image
  unless declaration.toString == "Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_spans
  unless declaration.toString == "Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_spans" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_order
  unless declaration.toString == "Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_order" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPreimageGeneratorR31.outerLift_power
  unless declaration.toString == "Feit.F4CyclicPreimageGeneratorR31.outerLift_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPreimageGeneratorR31.original_generator_data
  unless declaration.toString == "Feit.F4CyclicPreimageGeneratorR31.original_generator_data" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalNormalizedPieceR31.powerElement_eq_one
  unless declaration.toString == "Feit.F4RationalNormalizedPieceR31.powerElement_eq_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalNormalizedPieceR31.normalized_power
  unless declaration.toString == "Feit.F4RationalNormalizedPieceR31.normalized_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalNormalizedPieceR31.representation_subgroup
  unless declaration.toString == "Feit.F4RationalNormalizedPieceR31.representation_subgroup" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalNormalizedPieceR31.representation_generator
  unless declaration.toString == "Feit.F4RationalNormalizedPieceR31.representation_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalNormalizedPieceR31.character_subgroup
  unless declaration.toString == "Feit.F4RationalNormalizedPieceR31.character_subgroup" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalNormalizedPieceR31.coefficient_return
  unless declaration.toString == "Feit.F4RationalNormalizedPieceR31.coefficient_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalNormalizedPieceR31.character_return
  unless declaration.toString == "Feit.F4RationalNormalizedPieceR31.character_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.Geometry
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.Geometry" do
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
  let declaration := `Feit.F4RationalGradedPullbackR31.admissible
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.admissible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.admissibleAction
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.admissibleAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.admissibleStep
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.admissibleStep" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.admissibleFrobenius
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.admissibleFrobenius" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.normal
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.forwardUnit
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.forwardUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.inverseOperator
  unless declaration.toString == "Feit.F4RationalGradedPullbackR31.inverseOperator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.twoPart
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.twoPart" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPrimaryFactorsR31.oddPart
  unless declaration.toString == "Feit.F4CyclicPrimaryFactorsR31.oddPart" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CyclicPreimageGeneratorR31.quotientGenerator
  unless declaration.toString == "Feit.F4CyclicPreimageGeneratorR31.quotientGenerator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalNormalizedPieceR31.representation
  unless declaration.toString == "Feit.F4RationalNormalizedPieceR31.representation" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.CyclicJoiningPrescribedReturnsR31, `Feit.F4RationalGradedPullbackR31, `Feit.F4RationalCuspidalLowerR31, `Feit.F4RationalCuspidalScalarsR31, `Feit.F4CyclicPrimaryFactorsR31, `Feit.F4CyclicPreimageGeneratorR31, `Feit.F4RationalNormalizedPieceR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicJoiningPrescribedReturnsR31.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalGradedPullbackR31.forward_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalGradedPullbackR31.forwardUnit_val
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalGradedPullbackR31.inverseOperator_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalGradedPullbackR31.inverseOperator_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalLowerR31.original_eighth_line
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalLowerR31 `Feit.F4RationalCuspidalLowerR31.minus_lower_over_points
  unless declaration.toString == "_private.Feit.F4RationalCuspidalLowerR31.0.Feit.F4RationalCuspidalLowerR31.minus_lower_over_points" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalLowerR31.exists_original_minus_lower
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalScalarsR31.plus_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalScalarsR31.minus_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalScalarsR31.minus_ratio
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalScalarsR31.odd_twist_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalScalarsR31.odd_twist_ratio
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPrimaryFactorsR31.factor_order
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPrimaryFactorsR31.two_order
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPrimaryFactorsR31.odd_order
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPrimaryFactorsR31.two_card
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPrimaryFactorsR31.odd_card
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPrimaryFactorsR31.factors_complement
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPrimaryFactorsR31.original_factors
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPrimaryFactorsR31.original_two_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPreimageGeneratorR31.outerLift_val
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_image
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_spans
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_order
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPreimageGeneratorR31.outerLift_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4CyclicPreimageGeneratorR31.original_generator_data
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalNormalizedPieceR31.powerElement_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalNormalizedPieceR31.normalized_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalNormalizedPieceR31.representation_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalNormalizedPieceR31.representation_generator
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalNormalizedPieceR31.character_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalNormalizedPieceR31.coefficient_return
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalNormalizedPieceR31.character_return
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4RationalGradedPullbackR31.Geometry"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4RationalGradedPullbackR31.Geometry
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4RationalGradedPullbackR31.Geometry"
run_cmd do
  let declaration := `Feit.F4RationalGradedPullbackR31.Geometry.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.CyclicJoiningPrescribedReturnsR31.exists_extension
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.forward_power
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.forwardUnit_val
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.inverseOperator_power
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.inverseOperator_covariance
feit_assert_only_standard_axioms Feit.F4RationalCuspidalLowerR31.original_eighth_line
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalLowerR31 `Feit.F4RationalCuspidalLowerR31.minus_lower_over_points
  unless declaration.toString == "_private.Feit.F4RationalCuspidalLowerR31.0.Feit.F4RationalCuspidalLowerR31.minus_lower_over_points" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4RationalCuspidalLowerR31.exists_original_minus_lower
feit_assert_only_standard_axioms Feit.F4RationalCuspidalScalarsR31.plus_power
feit_assert_only_standard_axioms Feit.F4RationalCuspidalScalarsR31.minus_power
feit_assert_only_standard_axioms Feit.F4RationalCuspidalScalarsR31.minus_ratio
feit_assert_only_standard_axioms Feit.F4RationalCuspidalScalarsR31.odd_twist_power
feit_assert_only_standard_axioms Feit.F4RationalCuspidalScalarsR31.odd_twist_ratio
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.factor_order
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.two_order
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.odd_order
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.two_card
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.odd_card
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.factors_complement
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.original_factors
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.original_two_power
feit_assert_only_standard_axioms Feit.F4CyclicPreimageGeneratorR31.outerLift_val
feit_assert_only_standard_axioms Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_image
feit_assert_only_standard_axioms Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_spans
feit_assert_only_standard_axioms Feit.F4CyclicPreimageGeneratorR31.quotientGenerator_order
feit_assert_only_standard_axioms Feit.F4CyclicPreimageGeneratorR31.outerLift_power
feit_assert_only_standard_axioms Feit.F4CyclicPreimageGeneratorR31.original_generator_data
feit_assert_only_standard_axioms Feit.F4RationalNormalizedPieceR31.powerElement_eq_one
feit_assert_only_standard_axioms Feit.F4RationalNormalizedPieceR31.normalized_power
feit_assert_only_standard_axioms Feit.F4RationalNormalizedPieceR31.representation_subgroup
feit_assert_only_standard_axioms Feit.F4RationalNormalizedPieceR31.representation_generator
feit_assert_only_standard_axioms Feit.F4RationalNormalizedPieceR31.character_subgroup
feit_assert_only_standard_axioms Feit.F4RationalNormalizedPieceR31.coefficient_return
feit_assert_only_standard_axioms Feit.F4RationalNormalizedPieceR31.character_return
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.Geometry
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.admissible
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.admissibleAction
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.admissibleStep
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.admissibleFrobenius
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.normal
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.forwardUnit
feit_assert_only_standard_axioms Feit.F4RationalGradedPullbackR31.inverseOperator
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.twoPart
feit_assert_only_standard_axioms Feit.F4CyclicPrimaryFactorsR31.oddPart
feit_assert_only_standard_axioms Feit.F4CyclicPreimageGeneratorR31.quotientGenerator
feit_assert_only_standard_axioms Feit.F4RationalNormalizedPieceR31.representation
feit_assert_module_axioms Feit.CyclicJoiningPrescribedReturnsR31
feit_assert_module_axioms Feit.F4RationalGradedPullbackR31
feit_assert_module_axioms Feit.F4RationalCuspidalLowerR31
feit_assert_module_axioms Feit.F4RationalCuspidalScalarsR31
feit_assert_module_axioms Feit.F4CyclicPrimaryFactorsR31
feit_assert_module_axioms Feit.F4CyclicPreimageGeneratorR31
feit_assert_module_axioms Feit.F4RationalNormalizedPieceR31
