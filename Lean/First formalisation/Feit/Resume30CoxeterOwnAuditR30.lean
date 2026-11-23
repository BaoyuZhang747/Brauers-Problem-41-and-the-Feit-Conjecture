import Feit.AxiomGate
import Feit.G2CoxeterGalleryPairPowerR29
import Feit.G2CoxeterOriginalGalleryR29
import Feit.G2CoxeterEigenspacePullbackR29
import Feit.G2CoxeterUniformScalarNormalizationR29
import Feit.G2CoxeterOriginalNormalizationRootR29
import Feit.G2CoxeterLocalUpperR29
import Feit.G2CoxeterLocalModelR29
import Feit.NumberFieldTwoThreePlacesR29
import Feit.G2OriginalCoxeterLowerCarrierR29
import Feit.G2OriginalCoxeterLowerReturnR29
import Feit.G2OriginalCoxeterMatchedPairR29
import Feit.G2CoxeterOriginalGlobalUpperR29
import Feit.G2OriginalCoxeterConclusionR29

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.G2CoxeterGalleryPairPowerR29.pairOperator_sq
  unless declaration.toString == "Feit.G2CoxeterGalleryPairPowerR29.pairOperator_sq" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterGalleryPairPowerR29.pairOperator_pow_two_mul
  unless declaration.toString == "Feit.G2CoxeterGalleryPairPowerR29.pairOperator_pow_two_mul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.gamma_pow_action
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.gamma_pow_action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.frobenius_action
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.frobenius_action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.frobenius_gamma
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.frobenius_gamma" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.frobeniusThree_step
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.frobeniusThree_step" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.frobeniusThree_pow_step
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.frobeniusThree_pow_step" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.frobenius_step
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.frobenius_step" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.exceptional_covariance
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.exceptional_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.fullFrobenius_pow_val
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.fullFrobenius_pow_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.exceptional_pow_val
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.exceptional_pow_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.exceptional_power
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.exceptional_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.exceptional_frobenius_commute
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.exceptional_frobenius_commute" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.action_frobenius_commute
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.action_frobenius_commute" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.admissible_commutes
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.admissible_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.pullback_commutes
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.pullback_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.eigenSpace_stable
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.eigenSpace_stable" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.frobenius_scalar
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.frobenius_scalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.exceptional_pullback_power
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.exceptional_pullback_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.exceptionalPullbackUnit_val
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.exceptionalPullbackUnit_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator_power
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator_covariance
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar_pow
  unless declaration.toString == "Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar_pow" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar_ratio
  unless declaration.toString == "Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar_ratio" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalNormalizationRootR29.negativeThreeRoot_mem
  unless declaration.toString == "Feit.G2CoxeterOriginalNormalizationRootR29.negativeThreeRoot_mem" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot_value
  unless declaration.toString == "Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot_square
  unless declaration.toString == "Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalNormalizationRootR29.localRoot_square
  unless declaration.toString == "Feit.G2CoxeterOriginalNormalizationRootR29.localRoot_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.normalizedOperator_period
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.normalizedOperator_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.normalizedOperator_covariance
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.normalizedOperator_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.upper_inl
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.upper_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.root_power_fixed
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.root_power_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.localLine_generator
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.localLine_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.upper_coefficient_return
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.upper_coefficient_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.normal_trace
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.normal_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.original_invariant
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.original_invariant" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.normal_fixed
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.normal_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.exists_local_extension
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.exists_local_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.coefficientEmbedding_base
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.coefficientEmbedding_base" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.exists_coefficient_embedding
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.exists_coefficient_embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.compatible_base
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.compatible_base" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.value_embedding
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.value_embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.alpha_embedding
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.alpha_embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.localReturns_of_return
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.localReturns_of_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.original_localReturns
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.original_localReturns" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.NumberFieldTwoThreePlacesR29.places_above_three_finite
  unless declaration.toString == "Feit.NumberFieldTwoThreePlacesR29.places_above_three_finite" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.NumberFieldTwoThreePlacesR29.exists_dyadic_not_three
  unless declaration.toString == "Feit.NumberFieldTwoThreePlacesR29.exists_dyadic_not_three" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.exists_source_element
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.exists_source_element" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.langLower_card
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.langLower_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.beta_injective
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.beta_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.beta_field
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.beta_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.beta_original
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.beta_original" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.lower_lt_normal
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.lower_lt_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.same_carrier_line
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.same_carrier_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.carrier_lt_top
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.carrier_lt_top" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.carrierProperties_proof
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.carrierProperties_proof" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.exists_original_coxeter_carrier
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.exists_original_coxeter_carrier" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerReturnR29.beta_coefficient_fixed
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerReturnR29.beta_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerReturnR29.same_line_return
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerReturnR29.same_line_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerReturnR29.intersection
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerReturnR29.intersection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerReturnR29.lowerAlpha_field
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerReturnR29.lowerAlpha_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerReturnR29.lower_trace
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerReturnR29.lower_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerReturnR29.geometry
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerReturnR29.geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterMatchedPairR29.matched_of_upper
  unless declaration.toString == "Feit.G2OriginalCoxeterMatchedPairR29.matched_of_upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.restricted_base_compatibility
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.restricted_base_compatibility" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.original_base_compatibility
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.original_base_compatibility" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.original_local_root_power
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.original_local_root_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.local_condition
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.local_condition" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.local_condition_of_trace
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.local_condition_of_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.original_invariant_of_trace
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.original_invariant_of_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.original_root_power_mem
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.original_root_power_mem" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.exists_returns
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.exists_returns" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterConclusionR29.original_realization
  unless declaration.toString == "Feit.G2OriginalCoxeterConclusionR29.original_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterGalleryPairPowerR29.diagonal
  unless declaration.toString == "Feit.G2CoxeterGalleryPairPowerR29.diagonal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterGalleryPairPowerR29.pairOperator
  unless declaration.toString == "Feit.G2CoxeterGalleryPairPowerR29.pairOperator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.Geometry
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.Geometry" do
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
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.frobeniusThree
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.frobeniusThree" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.frobenius
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.frobenius" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.Gallery
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.Gallery" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.action
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.fullFrobenius
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.fullFrobenius" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.exceptional
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.exceptional" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.admissible
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.admissible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.admissibleAction
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.admissibleAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.admissibleFrobenius
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.admissibleFrobenius" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.admissibleExceptional
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.admissibleExceptional" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.eigenvalue
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.eigenvalue" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.eigenSpace
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.eigenSpace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.restrictedPullback
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.restrictedPullback" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.exceptionalPullbackUnit
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.exceptionalPullbackUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterEigenspacePullbackR29.normal
  unless declaration.toString == "Feit.G2CoxeterEigenspacePullbackR29.normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar
  unless declaration.toString == "Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot
  unless declaration.toString == "Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalNormalizationRootR29.localRoot
  unless declaration.toString == "Feit.G2CoxeterOriginalNormalizationRootR29.localRoot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.normalizedOperator
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.normalizedOperator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.upper
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.localLine
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.localLine" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.TraceRecognition
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.TraceRecognition" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.closureCharZero
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.closureCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.completionCharZero
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.completionCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalModelR29.closureIsAlgClosed
  unless declaration.toString == "Feit.G2CoxeterLocalModelR29.closureIsAlgClosed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.langLower
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.langLower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.langElement
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.langElement" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.langEquiv
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.langEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.beta
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.beta" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerCarrierR29.carrierProperties
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerCarrierR29.carrierProperties" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerReturnR29.intersectionEquiv
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerReturnR29.intersectionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterLowerReturnR29.lowerAlpha
  unless declaration.toString == "Feit.G2OriginalCoxeterLowerReturnR29.lowerAlpha" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.Cohomology
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.Cohomology" do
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
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.sourceFieldCase
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.sourceFieldCase" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.sourceFieldInClosure
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.sourceFieldInClosure" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.finiteAmbient
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.finiteAmbient" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.coefficientField
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.coefficientField" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.baseField
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.baseField" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.Places
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.Places" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.baseEquiv
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.baseEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.localBaseEmbedding
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.localBaseEmbedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.TraceInput
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.TraceInput" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.completionCharZero
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.completionCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.closureCharZero
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.closureCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterConclusionR29.UniformCohomologyInput
  unless declaration.toString == "Feit.G2OriginalCoxeterConclusionR29.UniformCohomologyInput" do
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
  let environment ← getEnv
  for moduleName in #[`Feit.G2CoxeterGalleryPairPowerR29, `Feit.G2CoxeterOriginalGalleryR29, `Feit.G2CoxeterEigenspacePullbackR29, `Feit.G2CoxeterUniformScalarNormalizationR29, `Feit.G2CoxeterOriginalNormalizationRootR29, `Feit.G2CoxeterLocalUpperR29, `Feit.G2CoxeterLocalModelR29, `Feit.NumberFieldTwoThreePlacesR29, `Feit.G2OriginalCoxeterLowerCarrierR29, `Feit.G2OriginalCoxeterLowerReturnR29, `Feit.G2OriginalCoxeterMatchedPairR29, `Feit.G2CoxeterOriginalGlobalUpperR29, `Feit.G2OriginalCoxeterConclusionR29] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterGalleryPairPowerR29.pairOperator_sq
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterGalleryPairPowerR29.pairOperator_pow_two_mul
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.gamma_pow_action
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.frobenius_action
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.frobenius_gamma
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.frobeniusThree_step
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.frobeniusThree_pow_step
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.frobenius_step
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.exceptional_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.fullFrobenius_pow_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.exceptional_pow_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGalleryR29.exceptional_power
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.exceptional_frobenius_commute
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.action_frobenius_commute
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.admissible_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.pullback_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.eigenSpace_stable
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.frobenius_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.exceptional_pullback_power
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.exceptionalPullbackUnit_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator_power
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar_pow
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar_ratio
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalNormalizationRootR29.negativeThreeRoot_mem
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot_square
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalNormalizationRootR29.localRoot_square
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.normalizedOperator_period
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.normalizedOperator_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.upper_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.root_power_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.localLine_generator
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.upper_coefficient_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.normal_trace
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.original_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.normal_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalUpperR29.exists_local_extension
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalModelR29.coefficientEmbedding_base
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalModelR29.exists_coefficient_embedding
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalModelR29.compatible_base
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalModelR29.value_embedding
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalModelR29.alpha_embedding
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalModelR29.localReturns_of_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterLocalModelR29.original_localReturns
feit_assert_no_direct_conclusion_hypothesis Feit.NumberFieldTwoThreePlacesR29.places_above_three_finite
feit_assert_no_direct_conclusion_hypothesis Feit.NumberFieldTwoThreePlacesR29.exists_dyadic_not_three
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.exists_source_element
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.langLower_card
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.beta_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.beta_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.beta_original
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.lower_lt_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.same_carrier_line
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.carrier_lt_top
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.carrierProperties_proof
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerCarrierR29.exists_original_coxeter_carrier
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerReturnR29.beta_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerReturnR29.same_line_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerReturnR29.intersection
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerReturnR29.lowerAlpha_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerReturnR29.lower_trace
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterLowerReturnR29.geometry
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterMatchedPairR29.matched_of_upper
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGlobalUpperR29.restricted_base_compatibility
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGlobalUpperR29.original_base_compatibility
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGlobalUpperR29.original_local_root_power
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGlobalUpperR29.local_condition
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGlobalUpperR29.local_condition_of_trace
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGlobalUpperR29.original_invariant_of_trace
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGlobalUpperR29.original_root_power_mem
feit_assert_no_direct_conclusion_hypothesis Feit.G2CoxeterOriginalGlobalUpperR29.exists_returns
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalCoxeterConclusionR29.original_realization
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.exists_returns
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.exists_returns" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterConclusionR29.original_realization
  unless declaration.toString == "Feit.G2OriginalCoxeterConclusionR29.original_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.Geometry
  unless declaration.toString == "Feit.G2CoxeterOriginalGalleryR29.Geometry" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2CoxeterLocalUpperR29.TraceRecognition
  unless declaration.toString == "Feit.G2CoxeterLocalUpperR29.TraceRecognition" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.Cohomology
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.Cohomology" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterConclusionR29.UniformCohomologyInput
  unless declaration.toString == "Feit.G2OriginalCoxeterConclusionR29.UniformCohomologyInput" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.TraceInput
  unless declaration.toString == "Feit.G2CoxeterOriginalGlobalUpperR29.TraceInput" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2CoxeterOriginalGalleryR29.Geometry"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2CoxeterOriginalGalleryR29.Geometry
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2CoxeterOriginalGalleryR29.Geometry"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2CoxeterLocalUpperR29.TraceRecognition"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2CoxeterLocalUpperR29.TraceRecognition
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2CoxeterLocalUpperR29.TraceRecognition"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2CoxeterOriginalGlobalUpperR29.Cohomology"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2CoxeterOriginalGlobalUpperR29.Cohomology
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2CoxeterOriginalGlobalUpperR29.Cohomology"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalCoxeterConclusionR29.UniformCohomologyInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2OriginalCoxeterConclusionR29.UniformCohomologyInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalCoxeterConclusionR29.UniformCohomologyInput"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2CoxeterOriginalGlobalUpperR29.TraceInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2CoxeterOriginalGlobalUpperR29.TraceInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2CoxeterOriginalGlobalUpperR29.TraceInput"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGalleryR29.Geometry.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2CoxeterOriginalGlobalUpperR29.Cohomology.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2OriginalCoxeterConclusionR29.UniformCohomologyInput.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.G2CoxeterGalleryPairPowerR29.pairOperator_sq
feit_assert_only_standard_axioms Feit.G2CoxeterGalleryPairPowerR29.pairOperator_pow_two_mul
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.gamma_pow_action
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.frobenius_action
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.frobenius_gamma
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.frobeniusThree_step
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.frobeniusThree_pow_step
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.frobenius_step
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.exceptional_covariance
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.fullFrobenius_pow_val
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.exceptional_pow_val
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.exceptional_power
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.exceptional_frobenius_commute
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.action_frobenius_commute
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.admissible_commutes
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.pullback_commutes
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.eigenSpace_stable
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.frobenius_scalar
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.exceptional_pullback_power
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.exceptionalPullbackUnit_val
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator_power
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator_covariance
feit_assert_only_standard_axioms Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar_pow
feit_assert_only_standard_axioms Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar_ratio
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalNormalizationRootR29.negativeThreeRoot_mem
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot_value
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot_square
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalNormalizationRootR29.localRoot_square
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.normalizedOperator_period
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.normalizedOperator_covariance
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.upper_inl
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.root_power_fixed
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.localLine_generator
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.upper_coefficient_return
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.normal_trace
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.original_invariant
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.normal_fixed
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.exists_local_extension
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.coefficientEmbedding_base
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.exists_coefficient_embedding
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.compatible_base
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.value_embedding
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.alpha_embedding
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.localReturns_of_return
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.original_localReturns
feit_assert_only_standard_axioms Feit.NumberFieldTwoThreePlacesR29.places_above_three_finite
feit_assert_only_standard_axioms Feit.NumberFieldTwoThreePlacesR29.exists_dyadic_not_three
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.exists_source_element
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.langLower_card
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.beta_injective
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.beta_field
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.beta_original
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.lower_lt_normal
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.same_carrier_line
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.carrier_lt_top
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.carrierProperties_proof
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.exists_original_coxeter_carrier
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerReturnR29.beta_coefficient_fixed
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerReturnR29.same_line_return
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerReturnR29.intersection
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerReturnR29.lowerAlpha_field
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerReturnR29.lower_trace
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerReturnR29.geometry
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterMatchedPairR29.matched_of_upper
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.restricted_base_compatibility
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.original_base_compatibility
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.original_local_root_power
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.local_condition
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.local_condition_of_trace
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.original_invariant_of_trace
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.original_root_power_mem
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.exists_returns
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterConclusionR29.original_realization
feit_assert_only_standard_axioms Feit.G2CoxeterGalleryPairPowerR29.diagonal
feit_assert_only_standard_axioms Feit.G2CoxeterGalleryPairPowerR29.pairOperator
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.Geometry
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.frobeniusThree
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.frobenius
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.Gallery
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.action
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.fullFrobenius
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGalleryR29.exceptional
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.admissible
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.admissibleAction
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.admissibleFrobenius
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.admissibleExceptional
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.eigenvalue
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.eigenSpace
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.restrictedPullback
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.exceptionalPullbackUnit
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.exceptionalOperator
feit_assert_only_standard_axioms Feit.G2CoxeterEigenspacePullbackR29.normal
feit_assert_only_standard_axioms Feit.G2CoxeterUniformScalarNormalizationR29.normalizingScalar
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalNormalizationRootR29.sourceRoot
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalNormalizationRootR29.localRoot
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.normalizedOperator
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.upper
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.localLine
feit_assert_only_standard_axioms Feit.G2CoxeterLocalUpperR29.TraceRecognition
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.closureCharZero
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.completionCharZero
feit_assert_only_standard_axioms Feit.G2CoxeterLocalModelR29.closureIsAlgClosed
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.langLower
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.langElement
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.langEquiv
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.beta
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerCarrierR29.carrierProperties
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerReturnR29.intersectionEquiv
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterLowerReturnR29.lowerAlpha
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.Cohomology
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.sourceFieldCase
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.sourceFieldInClosure
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.finiteAmbient
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.coefficientField
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.baseField
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.Places
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.baseEquiv
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.localBaseEmbedding
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.TraceInput
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.completionCharZero
feit_assert_only_standard_axioms Feit.G2CoxeterOriginalGlobalUpperR29.closureCharZero
feit_assert_only_standard_axioms Feit.G2OriginalCoxeterConclusionR29.UniformCohomologyInput
feit_assert_module_axioms Feit.G2CoxeterGalleryPairPowerR29
feit_assert_module_axioms Feit.G2CoxeterOriginalGalleryR29
feit_assert_module_axioms Feit.G2CoxeterEigenspacePullbackR29
feit_assert_module_axioms Feit.G2CoxeterUniformScalarNormalizationR29
feit_assert_module_axioms Feit.G2CoxeterOriginalNormalizationRootR29
feit_assert_module_axioms Feit.G2CoxeterLocalUpperR29
feit_assert_module_axioms Feit.G2CoxeterLocalModelR29
feit_assert_module_axioms Feit.NumberFieldTwoThreePlacesR29
feit_assert_module_axioms Feit.G2OriginalCoxeterLowerCarrierR29
feit_assert_module_axioms Feit.G2OriginalCoxeterLowerReturnR29
feit_assert_module_axioms Feit.G2OriginalCoxeterMatchedPairR29
feit_assert_module_axioms Feit.G2CoxeterOriginalGlobalUpperR29
feit_assert_module_axioms Feit.G2OriginalCoxeterConclusionR29
