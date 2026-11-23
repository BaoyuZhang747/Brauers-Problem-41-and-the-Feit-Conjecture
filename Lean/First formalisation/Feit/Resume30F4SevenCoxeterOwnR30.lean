import Feit.AxiomGate
import Feit.CoxeterGalleryEigenkernelR30
import Feit.F4CoxeterScalarNormalizationR30
import Feit.CoxeterGalleryLocalUpperR30
import Feit.CoxeterGalleryRegularGlobalR30
import Feit.F4CoxeterCoefficientRowsR30
import Feit.F4OriginalCoxeterUpperR30
import Feit.F4CoxeterCyclicLowerR30
import Feit.F4OriginalCoxeterLowerR30
import Feit.F4CoxeterMatchedPairR30
import Feit.F4OriginalCoxeterMatchedR30
import Feit.F4CoxeterLiteralPhasesR30

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.eigenSpace_stable
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.eigenSpace_stable" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.frobenius_scalar
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.frobenius_scalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.exceptional_pullback_power
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.exceptional_pullback_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.exceptionalPullbackUnit_val
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.exceptionalPullbackUnit_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator_power
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator_covariance
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterScalarNormalizationR30.fixed_factor_power
  unless declaration.toString == "Feit.F4CoxeterScalarNormalizationR30.fixed_factor_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterScalarNormalizationR30.rational_factor_power
  unless declaration.toString == "Feit.F4CoxeterScalarNormalizationR30.rational_factor_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterScalarNormalizationR30.square_root_factor_power
  unless declaration.toString == "Feit.F4CoxeterScalarNormalizationR30.square_root_factor_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.normalizedOperator_period
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.normalizedOperator_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.normalizedOperator_covariance
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.normalizedOperator_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.upper_inl
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.upper_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.root_power_fixed
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.root_power_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.localLine_generator
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.localLine_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.upper_coefficient_return
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.upper_coefficient_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.normal_trace
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.normal_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.original_invariant
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.original_invariant" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.normal_fixed
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.normal_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.exists_local_extension
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.exists_local_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.places_above_two_finite
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.places_above_two_finite" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.exists_ternary_not_two
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.exists_ternary_not_two" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.original_base_compatibility
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.original_base_compatibility" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.original_local_root_power
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.original_local_root_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.original_local_scale
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.original_local_scale" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.local_condition
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.local_condition" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.local_condition_of_trace
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.local_condition_of_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.original_invariant_of_trace
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.original_invariant_of_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.original_root_power_mem
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.original_root_power_mem" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.exists_returns
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.exists_returns" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.eighthRoot_value
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.eighthRoot_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.eighthRoot_square
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.eighthRoot_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.eighth_I_mem
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.eighth_I_mem" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.twelfth_I_mem
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.twelfth_I_mem" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.twelfthFactor_value
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.twelfthFactor_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.twelfth_eigenvalue
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.twelfth_eigenvalue" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.eighth_eigenvalue
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.eighth_eigenvalue" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterUpperR30.exists_same_root
  unless declaration.toString == "Feit.F4OriginalCoxeterUpperR30.exists_same_root" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterUpperR30.exists_upper_of_phase_power
  unless declaration.toString == "Feit.F4OriginalCoxeterUpperR30.exists_upper_of_phase_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterUpperR30.nonreal_phase_pow
  unless declaration.toString == "Feit.F4OriginalCoxeterUpperR30.nonreal_phase_pow" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterUpperR30.nonreal_upper
  unless declaration.toString == "Feit.F4OriginalCoxeterUpperR30.nonreal_upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterUpperR30.b2_upper
  unless declaration.toString == "Feit.F4OriginalCoxeterUpperR30.b2_upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.exists_faithful_value
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.exists_faithful_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.beta_field
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.beta_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.beta_original
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.beta_original" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.lower_lt_normal
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.lower_lt_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.intersection
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.intersection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.cover
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.lowerCharacter_field
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.lowerCharacter_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.lower_trace
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.lower_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.same_line_return
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.same_line_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterLowerR30.original_card
  unless declaration.toString == "Feit.F4OriginalCoxeterLowerR30.original_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4OriginalCoxeterLowerR30 `Feit.F4OriginalCoxeterLowerR30.select_original_values
  unless declaration.toString == "_private.Feit.F4OriginalCoxeterLowerR30.0.Feit.F4OriginalCoxeterLowerR30.select_original_values" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4OriginalCoxeterLowerR30 `Feit.F4OriginalCoxeterLowerR30.lower_over_points
  unless declaration.toString == "_private.Feit.F4OriginalCoxeterLowerR30.0.Feit.F4OriginalCoxeterLowerR30.lower_over_points" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterLowerR30.exists_original_lower
  unless declaration.toString == "Feit.F4OriginalCoxeterLowerR30.exists_original_lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterMatchedPairR30.matched_of_same_upper
  unless declaration.toString == "Feit.F4CoxeterMatchedPairR30.matched_of_same_upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterMatchedR30.exceptional_stabilizer
  unless declaration.toString == "Feit.F4OriginalCoxeterMatchedR30.exceptional_stabilizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterMatchedR30.exists_original_matched
  unless declaration.toString == "Feit.F4OriginalCoxeterMatchedR30.exists_original_matched" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterMatchedR30.nonreal_matched
  unless declaration.toString == "Feit.F4OriginalCoxeterMatchedR30.nonreal_matched" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterMatchedR30.b2_matched
  unless declaration.toString == "Feit.F4OriginalCoxeterMatchedR30.b2_matched" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterLiteralPhasesR30.exists_nonreal_unit
  unless declaration.toString == "Feit.F4CoxeterLiteralPhasesR30.exists_nonreal_unit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.eigenSpace
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.eigenSpace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.restrictedPullback
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.restrictedPullback" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.exceptionalPullbackUnit
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.exceptionalPullbackUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryEigenkernelR30.normal
  unless declaration.toString == "Feit.CoxeterGalleryEigenkernelR30.normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.normalizedOperator
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.normalizedOperator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.upper
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.localLine
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.localLine" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryLocalUpperR30.TraceRecognition
  unless declaration.toString == "Feit.CoxeterGalleryLocalUpperR30.TraceRecognition" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.sourceFieldCase
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.sourceFieldCase" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.finiteAmbient
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.finiteAmbient" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.coefficientField
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.coefficientField" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.baseField
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.baseField" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.Places
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.Places" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.baseEquiv
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.baseEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.localBaseEmbedding
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.localBaseEmbedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.localEigenvalue
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.localEigenvalue" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.TraceInput
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.TraceInput" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.completionCharZero
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.completionCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoxeterGalleryRegularGlobalR30.closureCharZero
  unless declaration.toString == "Feit.CoxeterGalleryRegularGlobalR30.closureCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.twoUnit
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.twoUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.eighthRoot
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.eighthRoot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCoefficientRowsR30.twelfthFactor
  unless declaration.toString == "Feit.F4CoxeterCoefficientRowsR30.twelfthFactor" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterUpperR30.UniformCohomologyInput
  unless declaration.toString == "Feit.F4OriginalCoxeterUpperR30.UniformCohomologyInput" do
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
  let declaration := `Feit.F4OriginalCoxeterUpperR30.UpperConclusion
  unless declaration.toString == "Feit.F4OriginalCoxeterUpperR30.UpperConclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterUpperR30.NonrealPhase
  unless declaration.toString == "Feit.F4OriginalCoxeterUpperR30.NonrealPhase" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.lower
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.element
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.element" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.carrier
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.carrier" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.lowerEquiv
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.lowerEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.beta
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.beta" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.geometry
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.intersectionEquiv
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.intersectionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4CoxeterCyclicLowerR30.lowerCharacter
  unless declaration.toString == "Feit.F4CoxeterCyclicLowerR30.lowerCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterLowerR30.originalFinite
  unless declaration.toString == "Feit.F4OriginalCoxeterLowerR30.originalFinite" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterMatchedR30.Conclusion
  unless declaration.toString == "Feit.F4OriginalCoxeterMatchedR30.Conclusion" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.CoxeterGalleryEigenkernelR30, `Feit.F4CoxeterScalarNormalizationR30, `Feit.CoxeterGalleryLocalUpperR30, `Feit.CoxeterGalleryRegularGlobalR30, `Feit.F4CoxeterCoefficientRowsR30, `Feit.F4OriginalCoxeterUpperR30, `Feit.F4CoxeterCyclicLowerR30, `Feit.F4OriginalCoxeterLowerR30, `Feit.F4CoxeterMatchedPairR30, `Feit.F4OriginalCoxeterMatchedR30, `Feit.F4CoxeterLiteralPhasesR30] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryEigenkernelR30.eigenSpace_stable
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryEigenkernelR30.frobenius_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryEigenkernelR30.exceptional_pullback_power
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryEigenkernelR30.exceptionalPullbackUnit_val
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator_power
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterScalarNormalizationR30.fixed_factor_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterScalarNormalizationR30.rational_factor_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterScalarNormalizationR30.square_root_factor_power
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.normalizedOperator_period
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.normalizedOperator_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.upper_inl
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.root_power_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.localLine_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.upper_coefficient_return
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.normal_trace
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.original_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.normal_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryLocalUpperR30.exists_local_extension
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.places_above_two_finite
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.exists_ternary_not_two
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.original_base_compatibility
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.original_local_root_power
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.original_local_scale
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.local_condition
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.local_condition_of_trace
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.original_invariant_of_trace
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.original_root_power_mem
feit_assert_no_direct_conclusion_hypothesis Feit.CoxeterGalleryRegularGlobalR30.exists_returns
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCoefficientRowsR30.eighthRoot_value
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCoefficientRowsR30.eighthRoot_square
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCoefficientRowsR30.eighth_I_mem
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCoefficientRowsR30.twelfth_I_mem
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCoefficientRowsR30.twelfthFactor_value
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCoefficientRowsR30.twelfth_eigenvalue
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCoefficientRowsR30.eighth_eigenvalue
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterUpperR30.exists_same_root
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterUpperR30.exists_upper_of_phase_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterUpperR30.nonreal_phase_pow
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterUpperR30.nonreal_upper
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterUpperR30.b2_upper
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCyclicLowerR30.exists_faithful_value
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCyclicLowerR30.beta_field
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCyclicLowerR30.beta_original
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCyclicLowerR30.lower_lt_normal
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCyclicLowerR30.intersection
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCyclicLowerR30.cover
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCyclicLowerR30.lowerCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCyclicLowerR30.lower_trace
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterCyclicLowerR30.same_line_return
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterLowerR30.original_card
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4OriginalCoxeterLowerR30 `Feit.F4OriginalCoxeterLowerR30.select_original_values
  unless declaration.toString == "_private.Feit.F4OriginalCoxeterLowerR30.0.Feit.F4OriginalCoxeterLowerR30.select_original_values" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4OriginalCoxeterLowerR30 `Feit.F4OriginalCoxeterLowerR30.lower_over_points
  unless declaration.toString == "_private.Feit.F4OriginalCoxeterLowerR30.0.Feit.F4OriginalCoxeterLowerR30.lower_over_points" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterLowerR30.exists_original_lower
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterMatchedPairR30.matched_of_same_upper
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterMatchedR30.exceptional_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterMatchedR30.exists_original_matched
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterMatchedR30.nonreal_matched
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterMatchedR30.b2_matched
feit_assert_no_direct_conclusion_hypothesis Feit.F4CoxeterLiteralPhasesR30.exists_nonreal_unit
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterMatchedR30.exists_original_matched
  unless declaration.toString == "Feit.F4OriginalCoxeterMatchedR30.exists_original_matched" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterMatchedR30.nonreal_matched
  unless declaration.toString == "Feit.F4OriginalCoxeterMatchedR30.nonreal_matched" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterMatchedR30.b2_matched
  unless declaration.toString == "Feit.F4OriginalCoxeterMatchedR30.b2_matched" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CoxeterGalleryLocalUpperR30.TraceRecognition"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.CoxeterGalleryLocalUpperR30.TraceRecognition
run_cmd do
  logInfo "FEIT_BODY_END Feit.CoxeterGalleryLocalUpperR30.TraceRecognition"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CoxeterGalleryRegularGlobalR30.TraceInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.CoxeterGalleryRegularGlobalR30.TraceInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.CoxeterGalleryRegularGlobalR30.TraceInput"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4OriginalCoxeterUpperR30.UniformCohomologyInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4OriginalCoxeterUpperR30.UniformCohomologyInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4OriginalCoxeterUpperR30.UniformCohomologyInput"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4OriginalCoxeterUpperR30.UpperConclusion"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4OriginalCoxeterUpperR30.UpperConclusion
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4OriginalCoxeterUpperR30.UpperConclusion"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4OriginalCoxeterUpperR30.NonrealPhase"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4OriginalCoxeterUpperR30.NonrealPhase
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4OriginalCoxeterUpperR30.NonrealPhase"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4OriginalCoxeterMatchedR30.Conclusion"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4OriginalCoxeterMatchedR30.Conclusion
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4OriginalCoxeterMatchedR30.Conclusion"
run_cmd do
  let declaration := `Feit.F4OriginalCoxeterUpperR30.UniformCohomologyInput.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.eigenSpace_stable
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.frobenius_scalar
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.exceptional_pullback_power
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.exceptionalPullbackUnit_val
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator_power
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator_covariance
feit_assert_only_standard_axioms Feit.F4CoxeterScalarNormalizationR30.fixed_factor_power
feit_assert_only_standard_axioms Feit.F4CoxeterScalarNormalizationR30.rational_factor_power
feit_assert_only_standard_axioms Feit.F4CoxeterScalarNormalizationR30.square_root_factor_power
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.normalizedOperator_period
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.normalizedOperator_covariance
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.upper_inl
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.root_power_fixed
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.localLine_generator
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.upper_coefficient_return
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.normal_trace
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.original_invariant
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.normal_fixed
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.exists_local_extension
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.places_above_two_finite
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.exists_ternary_not_two
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.original_base_compatibility
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.original_local_root_power
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.original_local_scale
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.local_condition
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.local_condition_of_trace
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.original_invariant_of_trace
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.original_root_power_mem
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.exists_returns
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.eighthRoot_value
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.eighthRoot_square
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.eighth_I_mem
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.twelfth_I_mem
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.twelfthFactor_value
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.twelfth_eigenvalue
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.eighth_eigenvalue
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterUpperR30.exists_same_root
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterUpperR30.exists_upper_of_phase_power
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterUpperR30.nonreal_phase_pow
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterUpperR30.nonreal_upper
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterUpperR30.b2_upper
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.exists_faithful_value
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.beta_field
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.beta_original
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.lower_lt_normal
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.intersection
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.cover
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.lowerCharacter_field
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.lower_trace
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.same_line_return
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterLowerR30.original_card
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4OriginalCoxeterLowerR30 `Feit.F4OriginalCoxeterLowerR30.select_original_values
  unless declaration.toString == "_private.Feit.F4OriginalCoxeterLowerR30.0.Feit.F4OriginalCoxeterLowerR30.select_original_values" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4OriginalCoxeterLowerR30 `Feit.F4OriginalCoxeterLowerR30.lower_over_points
  unless declaration.toString == "_private.Feit.F4OriginalCoxeterLowerR30.0.Feit.F4OriginalCoxeterLowerR30.lower_over_points" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterLowerR30.exists_original_lower
feit_assert_only_standard_axioms Feit.F4CoxeterMatchedPairR30.matched_of_same_upper
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterMatchedR30.exceptional_stabilizer
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterMatchedR30.exists_original_matched
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterMatchedR30.nonreal_matched
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterMatchedR30.b2_matched
feit_assert_only_standard_axioms Feit.F4CoxeterLiteralPhasesR30.exists_nonreal_unit
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.eigenSpace
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.restrictedPullback
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.exceptionalPullbackUnit
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.exceptionalOperator
feit_assert_only_standard_axioms Feit.CoxeterGalleryEigenkernelR30.normal
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.normalizedOperator
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.upper
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.localLine
feit_assert_only_standard_axioms Feit.CoxeterGalleryLocalUpperR30.TraceRecognition
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.sourceFieldCase
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.finiteAmbient
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.coefficientField
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.baseField
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.Places
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.baseEquiv
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.localBaseEmbedding
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.localEigenvalue
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.TraceInput
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.completionCharZero
feit_assert_only_standard_axioms Feit.CoxeterGalleryRegularGlobalR30.closureCharZero
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.twoUnit
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.eighthRoot
feit_assert_only_standard_axioms Feit.F4CoxeterCoefficientRowsR30.twelfthFactor
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterUpperR30.UniformCohomologyInput
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterUpperR30.UpperConclusion
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterUpperR30.NonrealPhase
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.lower
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.element
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.carrier
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.lowerEquiv
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.beta
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.geometry
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.intersectionEquiv
feit_assert_only_standard_axioms Feit.F4CoxeterCyclicLowerR30.lowerCharacter
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterLowerR30.originalFinite
feit_assert_only_standard_axioms Feit.F4OriginalCoxeterMatchedR30.Conclusion
feit_assert_module_axioms Feit.CoxeterGalleryEigenkernelR30
feit_assert_module_axioms Feit.F4CoxeterScalarNormalizationR30
feit_assert_module_axioms Feit.CoxeterGalleryLocalUpperR30
feit_assert_module_axioms Feit.CoxeterGalleryRegularGlobalR30
feit_assert_module_axioms Feit.F4CoxeterCoefficientRowsR30
feit_assert_module_axioms Feit.F4OriginalCoxeterUpperR30
feit_assert_module_axioms Feit.F4CoxeterCyclicLowerR30
feit_assert_module_axioms Feit.F4OriginalCoxeterLowerR30
feit_assert_module_axioms Feit.F4CoxeterMatchedPairR30
feit_assert_module_axioms Feit.F4OriginalCoxeterMatchedR30
feit_assert_module_axioms Feit.F4CoxeterLiteralPhasesR30
