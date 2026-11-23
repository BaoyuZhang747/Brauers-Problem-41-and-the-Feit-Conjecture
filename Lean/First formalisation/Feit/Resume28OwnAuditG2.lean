import Feit.AxiomGate
import Feit.CarterOppositionWeylCommutationR28
import Feit.CarterOppositeNormalizedRangeR27
import Feit.CarterGammaPositiveScalarR28
import Feit.G2PrincipalMultiplicityCyclicExtensionR28
import Feit.G2OriginalFixedSixR28
import Feit.CarterGammaFieldPowerInputR28

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositionWeylCommutationR28 `Feit.CarterOppositionWeylCommutationR28.eq_one_of_relative_roots_fixed
  unless declaration.toString == "_private.Feit.CarterOppositionWeylCommutationR28.0.Feit.CarterOppositionWeylCommutationR28.eq_one_of_relative_roots_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositionWeylCommutationR28 `Feit.CarterOppositionWeylCommutationR28.eq_of_relative_root_actions
  unless declaration.toString == "_private.Feit.CarterOppositionWeylCommutationR28.0.Feit.CarterOppositionWeylCommutationR28.eq_of_relative_root_actions" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositionWeylCommutationR28.opposition_commutes
  unless declaration.toString == "Feit.CarterOppositionWeylCommutationR28.opposition_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeNormalizedRangeR27 `Feit.CarterOppositeNormalizedRangeR27.power_on_vector
  unless declaration.toString == "_private.Feit.CarterOppositeNormalizedRangeR27.0.Feit.CarterOppositeNormalizedRangeR27.power_on_vector" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.normalized_value
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.normalized_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeNormalizedRangeR27 `Feit.CarterOppositeNormalizedRangeR27.restricted_power_value
  unless declaration.toString == "_private.Feit.CarterOppositeNormalizedRangeR27.0.Feit.CarterOppositeNormalizedRangeR27.restricted_power_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.normalized_period
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.normalized_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_value
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_period
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeNormalizedRangeR27 `Feit.CarterOppositeNormalizedRangeR27.raw_covariance
  unless declaration.toString == "_private.Feit.CarterOppositeNormalizedRangeR27.0.Feit.CarterOppositeNormalizedRangeR27.raw_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_covariance
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.extension_inl
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.extension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.extension_generator_value
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.extension_generator_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.sourceReturn_value
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.sourceReturn_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.extension_source_return
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.extension_source_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaPositiveScalarR28 `Feit.CarterGammaPositiveScalarR28.positive_word_square
  unless declaration.toString == "_private.Feit.CarterGammaPositiveScalarR28.0.Feit.CarterGammaPositiveScalarR28.positive_word_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterGammaPositiveScalarR28.exists_positive_scalar
  unless declaration.toString == "Feit.CarterGammaPositiveScalarR28.exists_positive_scalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation_tmul
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation_tmul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.normalized_covariance
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.normalized_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_inl
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_generator
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_irreducible
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_value
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_even_pow
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_even_pow" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine_generator
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientMap_normal
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientMap_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_coefficient_return
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_coefficient_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.transport_injective
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.transport_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.transport_fixed
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.transport_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalEmbedding_injective
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalEmbedding_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.lower_card
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.lower_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.lower_fixed
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.lower_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.lower_commutative
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.lower_commutative" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalV_val
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalV_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalZ_val
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalZ_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalV_order
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalV_order" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalZ_order
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalZ_order" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalV_commutes_originalZ
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalV_commutes_originalZ" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.recognition_v
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.recognition_v" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.recognition_z
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.recognition_z" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalLambda_injective
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalLambda_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalLambda_v
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalLambda_v" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalLambda_z
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalLambda_z" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalLambda_field
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalLambda_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalLambda_field_adjoin
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalLambda_field_adjoin" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterGammaFieldPowerInputR28.exists_same_exponents
  unless declaration.toString == "Feit.CarterGammaFieldPowerInputR28.exists_same_exponents" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.restricted
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.restricted" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.normalized
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.normalized" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.normalizedUnit
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.normalizedUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.extension
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.sourceReturn
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.sourceReturn" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeNormalizedRangeR27.rangeReturn
  unless declaration.toString == "Feit.CarterOppositeNormalizedRangeR27.rangeReturn" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine
  unless declaration.toString == "Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.fixedTransport
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.fixedTransport" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.transport
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.transport" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalEmbedding
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalEmbedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.lower
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalProductEquiv
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalProductEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalV
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalV" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalZ
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalZ" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedSixR28.originalLambda
  unless declaration.toString == "Feit.G2OriginalFixedSixR28.originalLambda" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers
  unless declaration.toString == "Feit.CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.CarterOppositionWeylCommutationR28, `Feit.CarterOppositeNormalizedRangeR27, `Feit.CarterGammaPositiveScalarR28, `Feit.G2PrincipalMultiplicityCyclicExtensionR28, `Feit.G2OriginalFixedSixR28, `Feit.CarterGammaFieldPowerInputR28] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositionWeylCommutationR28 `Feit.CarterOppositionWeylCommutationR28.eq_one_of_relative_roots_fixed
  unless declaration.toString == "_private.Feit.CarterOppositionWeylCommutationR28.0.Feit.CarterOppositionWeylCommutationR28.eq_one_of_relative_roots_fixed" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositionWeylCommutationR28 `Feit.CarterOppositionWeylCommutationR28.eq_of_relative_root_actions
  unless declaration.toString == "_private.Feit.CarterOppositionWeylCommutationR28.0.Feit.CarterOppositionWeylCommutationR28.eq_of_relative_root_actions" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositionWeylCommutationR28.opposition_commutes
feit_report_type Feit.CarterOppositionWeylCommutationR28.opposition_commutes
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeNormalizedRangeR27 `Feit.CarterOppositeNormalizedRangeR27.power_on_vector
  unless declaration.toString == "_private.Feit.CarterOppositeNormalizedRangeR27.0.Feit.CarterOppositeNormalizedRangeR27.power_on_vector" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeNormalizedRangeR27.normalized_value
feit_report_type Feit.CarterOppositeNormalizedRangeR27.normalized_value
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeNormalizedRangeR27 `Feit.CarterOppositeNormalizedRangeR27.restricted_power_value
  unless declaration.toString == "_private.Feit.CarterOppositeNormalizedRangeR27.0.Feit.CarterOppositeNormalizedRangeR27.restricted_power_value" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeNormalizedRangeR27.normalized_period
feit_report_type Feit.CarterOppositeNormalizedRangeR27.normalized_period
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_value
feit_report_type Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_value
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_period
feit_report_type Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_period
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeNormalizedRangeR27 `Feit.CarterOppositeNormalizedRangeR27.raw_covariance
  unless declaration.toString == "_private.Feit.CarterOppositeNormalizedRangeR27.0.Feit.CarterOppositeNormalizedRangeR27.raw_covariance" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_covariance
feit_report_type Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeNormalizedRangeR27.extension_inl
feit_report_type Feit.CarterOppositeNormalizedRangeR27.extension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeNormalizedRangeR27.extension_generator_value
feit_report_type Feit.CarterOppositeNormalizedRangeR27.extension_generator_value
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeNormalizedRangeR27.sourceReturn_value
feit_report_type Feit.CarterOppositeNormalizedRangeR27.sourceReturn_value
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeNormalizedRangeR27.extension_source_return
feit_report_type Feit.CarterOppositeNormalizedRangeR27.extension_source_return
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaPositiveScalarR28 `Feit.CarterGammaPositiveScalarR28.positive_word_square
  unless declaration.toString == "_private.Feit.CarterGammaPositiveScalarR28.0.Feit.CarterGammaPositiveScalarR28.positive_word_square" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterGammaPositiveScalarR28.exists_positive_scalar
feit_report_type Feit.CarterGammaPositiveScalarR28.exists_positive_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation_tmul
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation_tmul
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.normalized_covariance
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.normalized_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_inl
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_generator
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_generator
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_irreducible
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_value
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_even_pow
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_even_pow
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine_generator
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine_generator
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientMap_normal
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientMap_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_coefficient_return
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_coefficient_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.transport_injective
feit_report_type Feit.G2OriginalFixedSixR28.transport_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.transport_fixed
feit_report_type Feit.G2OriginalFixedSixR28.transport_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalEmbedding_injective
feit_report_type Feit.G2OriginalFixedSixR28.originalEmbedding_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.lower_card
feit_report_type Feit.G2OriginalFixedSixR28.lower_card
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.lower_fixed
feit_report_type Feit.G2OriginalFixedSixR28.lower_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.lower_commutative
feit_report_type Feit.G2OriginalFixedSixR28.lower_commutative
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalV_val
feit_report_type Feit.G2OriginalFixedSixR28.originalV_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalZ_val
feit_report_type Feit.G2OriginalFixedSixR28.originalZ_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalV_order
feit_report_type Feit.G2OriginalFixedSixR28.originalV_order
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalZ_order
feit_report_type Feit.G2OriginalFixedSixR28.originalZ_order
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalV_commutes_originalZ
feit_report_type Feit.G2OriginalFixedSixR28.originalV_commutes_originalZ
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.recognition_v
feit_report_type Feit.G2OriginalFixedSixR28.recognition_v
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.recognition_z
feit_report_type Feit.G2OriginalFixedSixR28.recognition_z
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalLambda_injective
feit_report_type Feit.G2OriginalFixedSixR28.originalLambda_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalLambda_v
feit_report_type Feit.G2OriginalFixedSixR28.originalLambda_v
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalLambda_z
feit_report_type Feit.G2OriginalFixedSixR28.originalLambda_z
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalLambda_field
feit_report_type Feit.G2OriginalFixedSixR28.originalLambda_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedSixR28.originalLambda_field_adjoin
feit_report_type Feit.G2OriginalFixedSixR28.originalLambda_field_adjoin
feit_assert_no_direct_conclusion_hypothesis Feit.CarterGammaFieldPowerInputR28.exists_same_exponents
feit_report_type Feit.CarterGammaFieldPowerInputR28.exists_same_exponents
feit_report_type Feit.CarterOppositeNormalizedRangeR27.restricted
feit_report_type Feit.CarterOppositeNormalizedRangeR27.normalized
feit_report_type Feit.CarterOppositeNormalizedRangeR27.normalizedUnit
feit_report_type Feit.CarterOppositeNormalizedRangeR27.extension
feit_report_type Feit.CarterOppositeNormalizedRangeR27.sourceReturn
feit_report_type Feit.CarterOppositeNormalizedRangeR27.rangeReturn
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit
feit_report_type Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine
feit_report_type Feit.G2OriginalFixedSixR28.fixedTransport
feit_report_type Feit.G2OriginalFixedSixR28.transport
feit_report_type Feit.G2OriginalFixedSixR28.originalEmbedding
feit_report_type Feit.G2OriginalFixedSixR28.lower
feit_report_type Feit.G2OriginalFixedSixR28.originalProductEquiv
feit_report_type Feit.G2OriginalFixedSixR28.originalV
feit_report_type Feit.G2OriginalFixedSixR28.originalZ
feit_report_type Feit.G2OriginalFixedSixR28.originalLambda
feit_report_type Feit.CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOppositeNormalizedRangeR27.restricted"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOppositeNormalizedRangeR27.restricted
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOppositeNormalizedRangeR27.restricted"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOppositeNormalizedRangeR27.normalized"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOppositeNormalizedRangeR27.normalized
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOppositeNormalizedRangeR27.normalized"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOppositeNormalizedRangeR27.normalizedUnit"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOppositeNormalizedRangeR27.normalizedUnit
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOppositeNormalizedRangeR27.normalizedUnit"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOppositeNormalizedRangeR27.extension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOppositeNormalizedRangeR27.extension
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOppositeNormalizedRangeR27.extension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOppositeNormalizedRangeR27.sourceReturn"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOppositeNormalizedRangeR27.sourceReturn
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOppositeNormalizedRangeR27.sourceReturn"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOppositeNormalizedRangeR27.rangeReturn"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOppositeNormalizedRangeR27.rangeReturn
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOppositeNormalizedRangeR27.rangeReturn"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedSixR28.fixedTransport"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedSixR28.fixedTransport
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedSixR28.fixedTransport"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedSixR28.transport"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedSixR28.transport
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedSixR28.transport"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedSixR28.originalEmbedding"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedSixR28.originalEmbedding
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedSixR28.originalEmbedding"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedSixR28.lower"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedSixR28.lower
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedSixR28.lower"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedSixR28.originalProductEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedSixR28.originalProductEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedSixR28.originalProductEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedSixR28.originalV"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedSixR28.originalV
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedSixR28.originalV"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedSixR28.originalZ"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedSixR28.originalZ
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedSixR28.originalZ"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedSixR28.originalLambda"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedSixR28.originalLambda
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedSixR28.originalLambda"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositionWeylCommutationR28 `Feit.CarterOppositionWeylCommutationR28.eq_one_of_relative_roots_fixed
  unless declaration.toString == "_private.Feit.CarterOppositionWeylCommutationR28.0.Feit.CarterOppositionWeylCommutationR28.eq_one_of_relative_roots_fixed" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositionWeylCommutationR28 `Feit.CarterOppositionWeylCommutationR28.eq_of_relative_root_actions
  unless declaration.toString == "_private.Feit.CarterOppositionWeylCommutationR28.0.Feit.CarterOppositionWeylCommutationR28.eq_of_relative_root_actions" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterOppositionWeylCommutationR28.opposition_commutes
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeNormalizedRangeR27 `Feit.CarterOppositeNormalizedRangeR27.power_on_vector
  unless declaration.toString == "_private.Feit.CarterOppositeNormalizedRangeR27.0.Feit.CarterOppositeNormalizedRangeR27.power_on_vector" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.normalized_value
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeNormalizedRangeR27 `Feit.CarterOppositeNormalizedRangeR27.restricted_power_value
  unless declaration.toString == "_private.Feit.CarterOppositeNormalizedRangeR27.0.Feit.CarterOppositeNormalizedRangeR27.restricted_power_value" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.normalized_period
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_value
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_period
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeNormalizedRangeR27 `Feit.CarterOppositeNormalizedRangeR27.raw_covariance
  unless declaration.toString == "_private.Feit.CarterOppositeNormalizedRangeR27.0.Feit.CarterOppositeNormalizedRangeR27.raw_covariance" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.normalizedUnit_covariance
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.extension_inl
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.extension_generator_value
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.sourceReturn_value
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.extension_source_return
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaPositiveScalarR28 `Feit.CarterGammaPositiveScalarR28.positive_word_square
  unless declaration.toString == "_private.Feit.CarterGammaPositiveScalarR28.0.Feit.CarterGammaPositiveScalarR28.positive_word_square" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterGammaPositiveScalarR28.exists_positive_scalar
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation_tmul
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.normalized_covariance
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_inl
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_generator
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_irreducible
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_value
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit_even_pow
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine_generator
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientMap_normal
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension_coefficient_return
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.transport_injective
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.transport_fixed
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalEmbedding_injective
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.lower_card
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.lower_fixed
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.lower_commutative
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalV_val
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalZ_val
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalV_order
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalZ_order
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalV_commutes_originalZ
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.recognition_v
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.recognition_z
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalLambda_injective
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalLambda_v
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalLambda_z
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalLambda_field
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalLambda_field_adjoin
feit_assert_only_standard_axioms Feit.CarterGammaFieldPowerInputR28.exists_same_exponents
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.restricted
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.normalized
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.normalizedUnit
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.extension
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.sourceReturn
feit_assert_only_standard_axioms Feit.CarterOppositeNormalizedRangeR27.rangeReturn
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.extension
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.coefficientRatioUnit
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28.returnLine
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.fixedTransport
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.transport
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalEmbedding
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.lower
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalProductEquiv
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalV
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalZ
feit_assert_only_standard_axioms Feit.G2OriginalFixedSixR28.originalLambda
feit_assert_only_standard_axioms Feit.CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers
feit_assert_module_axioms Feit.CarterOppositionWeylCommutationR28
feit_assert_module_axioms Feit.CarterOppositeNormalizedRangeR27
feit_assert_module_axioms Feit.CarterGammaPositiveScalarR28
feit_assert_module_axioms Feit.G2PrincipalMultiplicityCyclicExtensionR28
feit_assert_module_axioms Feit.G2OriginalFixedSixR28
feit_assert_module_axioms Feit.CarterGammaFieldPowerInputR28
