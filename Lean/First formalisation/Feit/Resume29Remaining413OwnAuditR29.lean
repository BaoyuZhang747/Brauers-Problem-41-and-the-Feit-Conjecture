import Feit.AxiomGate
import Feit.LocalCyclotomicRestrictionR29
import Feit.CyclicLeviPrescribedRepresentationR29
import Feit.ScalarNormalizedBaseChangeR29
import Feit.CuspidalNormalizedLeviPieceR29
import Feit.CuspidalNormalizedFamilyR29
import Feit.CuspidalSignedFamilyExtensionR29
import Feit.CuspidalSameRootLocalExtensionR29
import Feit.OriginalAdjointLocalValuesR29
import Feit.CyclicLeviPhaseLineTransportR29
import Feit.CarterLocalPhaseTransferR29
import Feit.CyclicLeviPrescribedCharacterR29
import Feit.CyclicLeviToralSameRootR29
import Feit.SameRootLocalFieldAttachmentR29
import Feit.CyclicLeviToralLocalExtensionR29
import Feit.SameRootCyclotomicLineR29
import Feit.CuspidalCohomologyScalarNormalizationR29
import Feit.CuspidalSignedVirtualBridgeR29
import Feit.CarterCuspidalLocalCorollaryR29
import Feit.CarterCuspidalAllPlacesCorollaryR29
import Feit.CarterToralLocalCorollaryR29

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.LocalCyclotomicRestrictionR29.exists_compatible_embedding
  unless declaration.toString == "Feit.LocalCyclotomicRestrictionR29.exists_compatible_embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.LocalCyclotomicRestrictionR29.restriction_commutes
  unless declaration.toString == "Feit.LocalCyclotomicRestrictionR29.restriction_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.LocalCyclotomicRestrictionR29.localRestriction_commutes
  unless declaration.toString == "Feit.LocalCyclotomicRestrictionR29.localRestriction_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.LocalCyclotomicRestrictionR29.exists_local_compatible_embedding
  unless declaration.toString == "Feit.LocalCyclotomicRestrictionR29.exists_local_compatible_embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.LocalCyclotomicRestrictionR29.localRestriction_fixes
  unless declaration.toString == "Feit.LocalCyclotomicRestrictionR29.localRestriction_fixes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.LocalCyclotomicRestrictionR29.localRestriction_fixes_character
  unless declaration.toString == "Feit.LocalCyclotomicRestrictionR29.localRestriction_fixes_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.LocalCyclotomicRestrictionR29.localRestriction_ratio
  unless declaration.toString == "Feit.LocalCyclotomicRestrictionR29.localRestriction_ratio" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.normalRepresentation_apply
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.normalRepresentation_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.generator_period
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.generator_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.powerElement_eq_one
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.powerElement_eq_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.normal_covariance
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.normal_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.generator_power
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.generator_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.representation_lowerHom
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.representation_lowerHom" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.representation_generator
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.representation_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.instRingHomInvPairToRingHomSymm_feit
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.instRingHomInvPairToRingHomSymm_feit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.instRingHomInvPairToRingHomSymm_feit_1
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.instRingHomInvPairToRingHomSymm_feit_1" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.representation_semilinear_return
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.representation_semilinear_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.extendedUnit_scalar
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.extendedUnit_scalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.normalized_apply
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.normalized_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.normalized_period
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.normalized_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.normalized_covariance
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.normalized_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_tmul
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_tmul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_baseChange
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_baseChange" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_representation
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_representation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_normalized
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_normalized" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedLeviPieceR29.inflated_covariance
  unless declaration.toString == "Feit.CuspidalNormalizedLeviPieceR29.inflated_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedLeviPieceR29.representation_lowerHom
  unless declaration.toString == "Feit.CuspidalNormalizedLeviPieceR29.representation_lowerHom" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedLeviPieceR29.representation_generator
  unless declaration.toString == "Feit.CuspidalNormalizedLeviPieceR29.representation_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedLeviPieceR29.character_lowerHom
  unless declaration.toString == "Feit.CuspidalNormalizedLeviPieceR29.character_lowerHom" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedLeviPieceR29.coefficient_return
  unless declaration.toString == "Feit.CuspidalNormalizedLeviPieceR29.coefficient_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedLeviPieceR29.character_return
  unless declaration.toString == "Feit.CuspidalNormalizedLeviPieceR29.character_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedFamilyR29.scalar_power
  unless declaration.toString == "Feit.CuspidalNormalizedFamilyR29.scalar_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedFamilyR29.scalar_ratio
  unless declaration.toString == "Feit.CuspidalNormalizedFamilyR29.scalar_ratio" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedFamilyR29.character_lowerHom
  unless declaration.toString == "Feit.CuspidalNormalizedFamilyR29.character_lowerHom" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedFamilyR29.character_return
  unless declaration.toString == "Feit.CuspidalNormalizedFamilyR29.character_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedFamilyR29.exists_virtual_family
  unless declaration.toString == "Feit.CuspidalNormalizedFamilyR29.exists_virtual_family" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalSignedFamilyExtensionR29.exists_extension
  unless declaration.toString == "Feit.CuspidalSignedFamilyExtensionR29.exists_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalSameRootLocalExtensionR29.exists_extension
  unless declaration.toString == "Feit.CuspidalSameRootLocalExtensionR29.exists_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OriginalAdjointLocalValuesR29.value_mem
  unless declaration.toString == "Feit.OriginalAdjointLocalValuesR29.value_mem" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OriginalAdjointLocalValuesR29.localValues_map
  unless declaration.toString == "Feit.OriginalAdjointLocalValuesR29.localValues_map" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OriginalAdjointLocalValuesR29.lower_field_le
  unless declaration.toString == "Feit.OriginalAdjointLocalValuesR29.lower_field_le" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OriginalAdjointLocalValuesR29.lower_value_dictionary
  unless declaration.toString == "Feit.OriginalAdjointLocalValuesR29.lower_value_dictionary" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPhaseLineTransportR29.line_mk
  unless declaration.toString == "Feit.CyclicLeviPhaseLineTransportR29.line_mk" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPhaseLineTransportR29.line_generator
  unless declaration.toString == "Feit.CyclicLeviPhaseLineTransportR29.line_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPhaseLineTransportR29.coefficient_return
  unless declaration.toString == "Feit.CyclicLeviPhaseLineTransportR29.coefficient_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterLocalPhaseTransferR29.exists_upper
  unless declaration.toString == "Feit.CarterLocalPhaseTransferR29.exists_upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedCharacterR29.exists_representation
  unless declaration.toString == "Feit.CyclicLeviPrescribedCharacterR29.exists_representation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviToralSameRootR29.exists_extension
  unless declaration.toString == "Feit.CyclicLeviToralSameRootR29.exists_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SameRootLocalFieldAttachmentR29.exists_same_root
  unless declaration.toString == "Feit.SameRootLocalFieldAttachmentR29.exists_same_root" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviToralLocalExtensionR29.exists_extension
  unless declaration.toString == "Feit.CyclicLeviToralLocalExtensionR29.exists_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SameRootCyclotomicLineR29.same_root_mem
  unless declaration.toString == "Feit.SameRootCyclotomicLineR29.same_root_mem" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SameRootCyclotomicLineR29.exists_same_root_unit
  unless declaration.toString == "Feit.SameRootCyclotomicLineR29.exists_same_root_unit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SameRootCyclotomicLineR29.ratio_pow_of_fixed
  unless declaration.toString == "Feit.SameRootCyclotomicLineR29.ratio_pow_of_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SameRootCyclotomicLineR29.quotientLine_generator
  unless declaration.toString == "Feit.SameRootCyclotomicLineR29.quotientLine_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_pow
  unless declaration.toString == "Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_pow" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_ne_zero
  unless declaration.toString == "Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_ne_zero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_ratio
  unless declaration.toString == "Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_ratio" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalSignedVirtualBridgeR29.closure_signedSum
  unless declaration.toString == "Feit.CuspidalSignedVirtualBridgeR29.closure_signedSum" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalSignedVirtualBridgeR29.restriction
  unless declaration.toString == "Feit.CuspidalSignedVirtualBridgeR29.restriction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalSignedVirtualBridgeR29.galois_return
  unless declaration.toString == "Feit.CuspidalSignedVirtualBridgeR29.galois_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalSignedVirtualBridgeR29.uniform_return
  unless declaration.toString == "Feit.CuspidalSignedVirtualBridgeR29.uniform_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterCuspidalLocalCorollaryR29.exists_local
  unless declaration.toString == "Feit.CarterCuspidalLocalCorollaryR29.exists_local" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterCuspidalAllPlacesCorollaryR29.exists_at_each_place
  unless declaration.toString == "Feit.CarterCuspidalAllPlacesCorollaryR29.exists_at_each_place" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterToralLocalCorollaryR29.exists_local
  unless declaration.toString == "Feit.CarterToralLocalCorollaryR29.exists_local" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterToralLocalCorollaryR29.exists_at_each_place
  unless declaration.toString == "Feit.CarterToralLocalCorollaryR29.exists_at_each_place" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.LocalCyclotomicRestrictionR29.restriction
  unless declaration.toString == "Feit.LocalCyclotomicRestrictionR29.restriction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.LocalCyclotomicRestrictionR29.localRestriction
  unless declaration.toString == "Feit.LocalCyclotomicRestrictionR29.localRestriction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.normalRepresentation
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.normalRepresentation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPrescribedRepresentationR29.representation
  unless declaration.toString == "Feit.CyclicLeviPrescribedRepresentationR29.representation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.extendedUnit
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.extendedUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.normalized
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.normalized" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv
  unless declaration.toString == "Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedLeviPieceR29.representation
  unless declaration.toString == "Feit.CuspidalNormalizedLeviPieceR29.representation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedFamilyR29.scalar
  unless declaration.toString == "Feit.CuspidalNormalizedFamilyR29.scalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalNormalizedFamilyR29.representation
  unless declaration.toString == "Feit.CuspidalNormalizedFamilyR29.representation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OriginalAdjointLocalValuesR29.localValues
  unless declaration.toString == "Feit.OriginalAdjointLocalValuesR29.localValues" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviPhaseLineTransportR29.line
  unless declaration.toString == "Feit.CyclicLeviPhaseLineTransportR29.line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SameRootCyclotomicLineR29.quotientLine
  unless declaration.toString == "Feit.SameRootCyclotomicLineR29.quotientLine" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalSignedVirtualBridgeR29.closureAddHom
  unless declaration.toString == "Feit.CuspidalSignedVirtualBridgeR29.closureAddHom" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalSignedVirtualBridgeR29.signedSum
  unless declaration.toString == "Feit.CuspidalSignedVirtualBridgeR29.signedSum" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CuspidalSignedVirtualBridgeR29.complexLine
  unless declaration.toString == "Feit.CuspidalSignedVirtualBridgeR29.complexLine" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.LocalCyclotomicRestrictionR29, `Feit.CyclicLeviPrescribedRepresentationR29, `Feit.ScalarNormalizedBaseChangeR29, `Feit.CuspidalNormalizedLeviPieceR29, `Feit.CuspidalNormalizedFamilyR29, `Feit.CuspidalSignedFamilyExtensionR29, `Feit.CuspidalSameRootLocalExtensionR29, `Feit.OriginalAdjointLocalValuesR29, `Feit.CyclicLeviPhaseLineTransportR29, `Feit.CarterLocalPhaseTransferR29, `Feit.CyclicLeviPrescribedCharacterR29, `Feit.CyclicLeviToralSameRootR29, `Feit.SameRootLocalFieldAttachmentR29, `Feit.CyclicLeviToralLocalExtensionR29, `Feit.SameRootCyclotomicLineR29, `Feit.CuspidalCohomologyScalarNormalizationR29, `Feit.CuspidalSignedVirtualBridgeR29, `Feit.CarterCuspidalLocalCorollaryR29, `Feit.CarterCuspidalAllPlacesCorollaryR29, `Feit.CarterToralLocalCorollaryR29] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.LocalCyclotomicRestrictionR29.exists_compatible_embedding
feit_assert_no_direct_conclusion_hypothesis Feit.LocalCyclotomicRestrictionR29.restriction_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.LocalCyclotomicRestrictionR29.localRestriction_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.LocalCyclotomicRestrictionR29.exists_local_compatible_embedding
feit_assert_no_direct_conclusion_hypothesis Feit.LocalCyclotomicRestrictionR29.localRestriction_fixes
feit_assert_no_direct_conclusion_hypothesis Feit.LocalCyclotomicRestrictionR29.localRestriction_fixes_character
feit_assert_no_direct_conclusion_hypothesis Feit.LocalCyclotomicRestrictionR29.localRestriction_ratio
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.normalRepresentation_apply
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.generator_period
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.powerElement_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.normal_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.generator_power
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.representation_lowerHom
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.representation_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.instRingHomInvPairToRingHomSymm_feit
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.instRingHomInvPairToRingHomSymm_feit_1
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedRepresentationR29.representation_semilinear_return
feit_assert_no_direct_conclusion_hypothesis Feit.ScalarNormalizedBaseChangeR29.extendedUnit_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.ScalarNormalizedBaseChangeR29.normalized_apply
feit_assert_no_direct_conclusion_hypothesis Feit.ScalarNormalizedBaseChangeR29.normalized_period
feit_assert_no_direct_conclusion_hypothesis Feit.ScalarNormalizedBaseChangeR29.normalized_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_tmul
feit_assert_no_direct_conclusion_hypothesis Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_baseChange
feit_assert_no_direct_conclusion_hypothesis Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_representation
feit_assert_no_direct_conclusion_hypothesis Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_normalized
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedLeviPieceR29.inflated_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedLeviPieceR29.representation_lowerHom
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedLeviPieceR29.representation_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedLeviPieceR29.character_lowerHom
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedLeviPieceR29.coefficient_return
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedLeviPieceR29.character_return
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedFamilyR29.scalar_power
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedFamilyR29.scalar_ratio
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedFamilyR29.character_lowerHom
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedFamilyR29.character_return
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalNormalizedFamilyR29.exists_virtual_family
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalSignedFamilyExtensionR29.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalSameRootLocalExtensionR29.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalAdjointLocalValuesR29.value_mem
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalAdjointLocalValuesR29.localValues_map
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalAdjointLocalValuesR29.lower_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalAdjointLocalValuesR29.lower_value_dictionary
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPhaseLineTransportR29.line_mk
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPhaseLineTransportR29.line_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPhaseLineTransportR29.coefficient_return
feit_assert_no_direct_conclusion_hypothesis Feit.CarterLocalPhaseTransferR29.exists_upper
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviPrescribedCharacterR29.exists_representation
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviToralSameRootR29.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.SameRootLocalFieldAttachmentR29.exists_same_root
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviToralLocalExtensionR29.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.SameRootCyclotomicLineR29.same_root_mem
feit_assert_no_direct_conclusion_hypothesis Feit.SameRootCyclotomicLineR29.exists_same_root_unit
feit_assert_no_direct_conclusion_hypothesis Feit.SameRootCyclotomicLineR29.ratio_pow_of_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.SameRootCyclotomicLineR29.quotientLine_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_pow
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_ratio
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalSignedVirtualBridgeR29.closure_signedSum
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalSignedVirtualBridgeR29.restriction
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalSignedVirtualBridgeR29.galois_return
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalSignedVirtualBridgeR29.uniform_return
feit_assert_no_direct_conclusion_hypothesis Feit.CarterCuspidalLocalCorollaryR29.exists_local
feit_assert_no_direct_conclusion_hypothesis Feit.CarterCuspidalAllPlacesCorollaryR29.exists_at_each_place
feit_assert_no_direct_conclusion_hypothesis Feit.CarterToralLocalCorollaryR29.exists_local
feit_assert_no_direct_conclusion_hypothesis Feit.CarterToralLocalCorollaryR29.exists_at_each_place
run_cmd do
  let declaration := `Feit.CarterCuspidalLocalCorollaryR29.exists_local
  unless declaration.toString == "Feit.CarterCuspidalLocalCorollaryR29.exists_local" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.CarterCuspidalAllPlacesCorollaryR29.exists_at_each_place
  unless declaration.toString == "Feit.CarterCuspidalAllPlacesCorollaryR29.exists_at_each_place" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.CarterToralLocalCorollaryR29.exists_local
  unless declaration.toString == "Feit.CarterToralLocalCorollaryR29.exists_local" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.CarterToralLocalCorollaryR29.exists_at_each_place
  unless declaration.toString == "Feit.CarterToralLocalCorollaryR29.exists_at_each_place" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.LocalCyclotomicRestrictionR29.exists_compatible_embedding
feit_assert_only_standard_axioms Feit.LocalCyclotomicRestrictionR29.restriction_commutes
feit_assert_only_standard_axioms Feit.LocalCyclotomicRestrictionR29.localRestriction_commutes
feit_assert_only_standard_axioms Feit.LocalCyclotomicRestrictionR29.exists_local_compatible_embedding
feit_assert_only_standard_axioms Feit.LocalCyclotomicRestrictionR29.localRestriction_fixes
feit_assert_only_standard_axioms Feit.LocalCyclotomicRestrictionR29.localRestriction_fixes_character
feit_assert_only_standard_axioms Feit.LocalCyclotomicRestrictionR29.localRestriction_ratio
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.normalRepresentation_apply
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.generator_period
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.powerElement_eq_one
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.normal_covariance
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.generator_power
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.representation_lowerHom
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.representation_generator
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.instRingHomInvPairToRingHomSymm_feit
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.instRingHomInvPairToRingHomSymm_feit_1
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.representation_semilinear_return
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.extendedUnit_scalar
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.normalized_apply
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.normalized_period
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.normalized_covariance
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_tmul
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_baseChange
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_representation
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv_normalized
feit_assert_only_standard_axioms Feit.CuspidalNormalizedLeviPieceR29.inflated_covariance
feit_assert_only_standard_axioms Feit.CuspidalNormalizedLeviPieceR29.representation_lowerHom
feit_assert_only_standard_axioms Feit.CuspidalNormalizedLeviPieceR29.representation_generator
feit_assert_only_standard_axioms Feit.CuspidalNormalizedLeviPieceR29.character_lowerHom
feit_assert_only_standard_axioms Feit.CuspidalNormalizedLeviPieceR29.coefficient_return
feit_assert_only_standard_axioms Feit.CuspidalNormalizedLeviPieceR29.character_return
feit_assert_only_standard_axioms Feit.CuspidalNormalizedFamilyR29.scalar_power
feit_assert_only_standard_axioms Feit.CuspidalNormalizedFamilyR29.scalar_ratio
feit_assert_only_standard_axioms Feit.CuspidalNormalizedFamilyR29.character_lowerHom
feit_assert_only_standard_axioms Feit.CuspidalNormalizedFamilyR29.character_return
feit_assert_only_standard_axioms Feit.CuspidalNormalizedFamilyR29.exists_virtual_family
feit_assert_only_standard_axioms Feit.CuspidalSignedFamilyExtensionR29.exists_extension
feit_assert_only_standard_axioms Feit.CuspidalSameRootLocalExtensionR29.exists_extension
feit_assert_only_standard_axioms Feit.OriginalAdjointLocalValuesR29.value_mem
feit_assert_only_standard_axioms Feit.OriginalAdjointLocalValuesR29.localValues_map
feit_assert_only_standard_axioms Feit.OriginalAdjointLocalValuesR29.lower_field_le
feit_assert_only_standard_axioms Feit.OriginalAdjointLocalValuesR29.lower_value_dictionary
feit_assert_only_standard_axioms Feit.CyclicLeviPhaseLineTransportR29.line_mk
feit_assert_only_standard_axioms Feit.CyclicLeviPhaseLineTransportR29.line_generator
feit_assert_only_standard_axioms Feit.CyclicLeviPhaseLineTransportR29.coefficient_return
feit_assert_only_standard_axioms Feit.CarterLocalPhaseTransferR29.exists_upper
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedCharacterR29.exists_representation
feit_assert_only_standard_axioms Feit.CyclicLeviToralSameRootR29.exists_extension
feit_assert_only_standard_axioms Feit.SameRootLocalFieldAttachmentR29.exists_same_root
feit_assert_only_standard_axioms Feit.CyclicLeviToralLocalExtensionR29.exists_extension
feit_assert_only_standard_axioms Feit.SameRootCyclotomicLineR29.same_root_mem
feit_assert_only_standard_axioms Feit.SameRootCyclotomicLineR29.exists_same_root_unit
feit_assert_only_standard_axioms Feit.SameRootCyclotomicLineR29.ratio_pow_of_fixed
feit_assert_only_standard_axioms Feit.SameRootCyclotomicLineR29.quotientLine_generator
feit_assert_only_standard_axioms Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_pow
feit_assert_only_standard_axioms Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_ne_zero
feit_assert_only_standard_axioms Feit.CuspidalCohomologyScalarNormalizationR29.normalized_scalar_ratio
feit_assert_only_standard_axioms Feit.CuspidalSignedVirtualBridgeR29.closure_signedSum
feit_assert_only_standard_axioms Feit.CuspidalSignedVirtualBridgeR29.restriction
feit_assert_only_standard_axioms Feit.CuspidalSignedVirtualBridgeR29.galois_return
feit_assert_only_standard_axioms Feit.CuspidalSignedVirtualBridgeR29.uniform_return
feit_assert_only_standard_axioms Feit.CarterCuspidalLocalCorollaryR29.exists_local
feit_assert_only_standard_axioms Feit.CarterCuspidalAllPlacesCorollaryR29.exists_at_each_place
feit_assert_only_standard_axioms Feit.CarterToralLocalCorollaryR29.exists_local
feit_assert_only_standard_axioms Feit.CarterToralLocalCorollaryR29.exists_at_each_place
feit_assert_only_standard_axioms Feit.LocalCyclotomicRestrictionR29.restriction
feit_assert_only_standard_axioms Feit.LocalCyclotomicRestrictionR29.localRestriction
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.normalRepresentation
feit_assert_only_standard_axioms Feit.CyclicLeviPrescribedRepresentationR29.representation
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.extendedUnit
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.normalized
feit_assert_only_standard_axioms Feit.ScalarNormalizedBaseChangeR29.coefficientEquiv
feit_assert_only_standard_axioms Feit.CuspidalNormalizedLeviPieceR29.representation
feit_assert_only_standard_axioms Feit.CuspidalNormalizedFamilyR29.scalar
feit_assert_only_standard_axioms Feit.CuspidalNormalizedFamilyR29.representation
feit_assert_only_standard_axioms Feit.OriginalAdjointLocalValuesR29.localValues
feit_assert_only_standard_axioms Feit.CyclicLeviPhaseLineTransportR29.line
feit_assert_only_standard_axioms Feit.SameRootCyclotomicLineR29.quotientLine
feit_assert_only_standard_axioms Feit.CuspidalSignedVirtualBridgeR29.closureAddHom
feit_assert_only_standard_axioms Feit.CuspidalSignedVirtualBridgeR29.signedSum
feit_assert_only_standard_axioms Feit.CuspidalSignedVirtualBridgeR29.complexLine
feit_assert_module_axioms Feit.LocalCyclotomicRestrictionR29
feit_assert_module_axioms Feit.CyclicLeviPrescribedRepresentationR29
feit_assert_module_axioms Feit.ScalarNormalizedBaseChangeR29
feit_assert_module_axioms Feit.CuspidalNormalizedLeviPieceR29
feit_assert_module_axioms Feit.CuspidalNormalizedFamilyR29
feit_assert_module_axioms Feit.CuspidalSignedFamilyExtensionR29
feit_assert_module_axioms Feit.CuspidalSameRootLocalExtensionR29
feit_assert_module_axioms Feit.OriginalAdjointLocalValuesR29
feit_assert_module_axioms Feit.CyclicLeviPhaseLineTransportR29
feit_assert_module_axioms Feit.CarterLocalPhaseTransferR29
feit_assert_module_axioms Feit.CyclicLeviPrescribedCharacterR29
feit_assert_module_axioms Feit.CyclicLeviToralSameRootR29
feit_assert_module_axioms Feit.SameRootLocalFieldAttachmentR29
feit_assert_module_axioms Feit.CyclicLeviToralLocalExtensionR29
feit_assert_module_axioms Feit.SameRootCyclotomicLineR29
feit_assert_module_axioms Feit.CuspidalCohomologyScalarNormalizationR29
feit_assert_module_axioms Feit.CuspidalSignedVirtualBridgeR29
feit_assert_module_axioms Feit.CarterCuspidalLocalCorollaryR29
feit_assert_module_axioms Feit.CarterCuspidalAllPlacesCorollaryR29
feit_assert_module_axioms Feit.CarterToralLocalCorollaryR29
