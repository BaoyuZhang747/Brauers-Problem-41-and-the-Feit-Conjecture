import Feit.AxiomGate
import Feit.HeckeOriginalProjectorCoefficientFixedR28
import Feit.HeckeOriginalConstituentCoefficientFixedR28
import Feit.ComplexIntegralFixedFieldInputR28
import Feit.CyclicLeviFieldInductionR28
import Feit.CyclicLeviFieldResponseR28
import Feit.CyclicLeviCharacterLineR28
import Feit.CommutantAmbientImageR28
import Feit.TwistedFixedPointCommutantR28
import Feit.G2OriginalLangPropernessR28
import Feit.G2OriginalOddLangReturnR28
import Feit.G2OriginalOddUpperLowerReturnR28
import Feit.G2OriginalFixedThreeR28
import Feit.G2OriginalTrivialLowerR28
import Feit.G2OriginalFlagOperatorsR28
import Feit.G2PrincipalEvenTwistR28
import Feit.G2OriginalPrincipalInterfacesR28
import Feit.G2OriginalPrincipalUpperR28
import Feit.G2OriginalPrincipalEvenUpperR28
import Feit.CarterGammaCanonicalRawPairingR28
import Feit.CarterOppositionCanonicalRawPairingR28
import Feit.G2OriginalEvenUpperLowerReturnR28
import Feit.G2OriginalPrincipalRationalFieldsR28
import Feit.HeckePrescribedSplittingInputR28
import Feit.CarterOriginalConstituentFieldR28
import Feit.CarterOriginalPrescribedConstituentFieldR28

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.HeckeOriginalProjectorCoefficientFixedR28.exists_common_projector
  unless declaration.toString == "Feit.HeckeOriginalProjectorCoefficientFixedR28.exists_common_projector" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckeOriginalConstituentCoefficientFixedR28.character_fixed_of_projector
  unless declaration.toString == "Feit.HeckeOriginalConstituentCoefficientFixedR28.character_fixed_of_projector" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckeOriginalConstituentCoefficientFixedR28.component_character
  unless declaration.toString == "Feit.HeckeOriginalConstituentCoefficientFixedR28.component_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ComplexIntegralFixedFieldInputR28.character_field_le
  unless declaration.toString == "Feit.ComplexIntegralFixedFieldInputR28.character_field_le" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CyclicLeviFieldInductionR28 `Feit.CyclicLeviFieldInductionR28.action_one
  unless declaration.toString == "_private.Feit.CyclicLeviFieldInductionR28.0.Feit.CyclicLeviFieldInductionR28.action_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.inflated_covariance
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.inflated_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.field_value
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.field_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.field_raw_value
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.field_raw_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.field_pow_value
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.field_pow_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.field_period
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.field_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.field_conjugation
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.field_conjugation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.extension_inl
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.extension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.extension_generator
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.extension_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.inflation_restriction
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.inflation_restriction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.restrictionEquiv_apply
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.restrictionEquiv_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.restriction_normal
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.restriction_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.restriction_generator
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.restriction_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.inductionEquiv_apply
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.inductionEquiv_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldResponseR28.exists_return
  unless declaration.toString == "Feit.CyclicLeviFieldResponseR28.exists_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviCharacterLineR28.line_unique
  unless declaration.toString == "Feit.CyclicLeviCharacterLineR28.line_unique" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.componentMap_apply
  unless declaration.toString == "Feit.CommutantAmbientImageR28.componentMap_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.componentMap_injective
  unless declaration.toString == "Feit.CommutantAmbientImageR28.componentMap_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.componentEquiv_value
  unless declaration.toString == "Feit.CommutantAmbientImageR28.componentEquiv_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.range_eq_projector
  unless declaration.toString == "Feit.CommutantAmbientImageR28.range_eq_projector" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.mem_image_iff
  unless declaration.toString == "Feit.CommutantAmbientImageR28.mem_image_iff" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.image_character
  unless declaration.toString == "Feit.CommutantAmbientImageR28.image_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TwistedFixedPointCommutantR28.fixed_point_commutes
  unless declaration.toString == "Feit.TwistedFixedPointCommutantR28.fixed_point_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLangPropernessR28.order_polynomial_large
  unless declaration.toString == "Feit.G2OriginalLangPropernessR28.order_polynomial_large" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLangPropernessR28.lower_lt_normal
  unless declaration.toString == "Feit.G2OriginalLangPropernessR28.lower_lt_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalLangPropernessR28.carrier_lt_top
  unless declaration.toString == "Feit.G2OriginalLangPropernessR28.carrier_lt_top" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangReturnR28.prescribed_line_return
  unless declaration.toString == "Feit.G2OriginalOddLangReturnR28.prescribed_line_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangReturnR28.beta_coefficient_fixed
  unless declaration.toString == "Feit.G2OriginalOddLangReturnR28.beta_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangReturnR28.same_line_return
  unless declaration.toString == "Feit.G2OriginalOddLangReturnR28.same_line_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddUpperLowerReturnR28.extension_fixes_same_zeta
  unless declaration.toString == "Feit.G2OriginalOddUpperLowerReturnR28.extension_fixes_same_zeta" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddUpperLowerReturnR28.same_upper_return
  unless declaration.toString == "Feit.G2OriginalOddUpperLowerReturnR28.same_upper_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddUpperLowerReturnR28.exists_same_upper_return
  unless declaration.toString == "Feit.G2OriginalOddUpperLowerReturnR28.exists_same_upper_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.embedding_injective
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.embedding_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.lower_card
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.lower_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.lower_fixed
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.lower_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.lower_commutative
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.lower_commutative" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.generator_same_originalZ
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.generator_same_originalZ" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.originalPsi_injective
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.originalPsi_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.originalPsi_generator
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.originalPsi_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.originalPsi_field
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.originalPsi_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.trivialLang
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.trivialLang" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.element_eq_outer
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.element_eq_outer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.lowerEquiv_original
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.lowerEquiv_original" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.lower_card
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.lower_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.beta_injective
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.beta_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.beta_field
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.beta_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.beta_original
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.beta_original" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.same_carrier_line
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.same_carrier_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.beta_coefficient_fixed
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.beta_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.same_line_fixed
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.same_line_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.lower_lt_normal
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.lower_lt_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.carrier_lt_top
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.carrier_lt_top" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.kernel_conjugation
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.kernel_conjugation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.kernel_intertwining
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.kernel_intertwining" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.flag_covariance
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.flag_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.flag_power_mk
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.flag_power_mk" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.flag_period
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.flag_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.flag_conjugation
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.flag_conjugation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.exceptional_period
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.exceptional_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.exceptional_normal_conjugation
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.exceptional_normal_conjugation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.normal_hecke_commutation
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.normal_hecke_commutation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.exceptional_generator_swap
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.exceptional_generator_swap" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.iUnit_even_period
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.iUnit_even_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.iLine_generator
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.iLine_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.iResponse_value
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.iResponse_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.returnLine_false_eq_response
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.returnLine_false_eq_response" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.returnLine_true_eq_one
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.returnLine_true_eq_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.inverseILine_inl
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.inverseILine_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.evenExtension_inl
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.evenExtension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.evenExtension_generator
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.evenExtension_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.evenExtension_irreducible
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.evenExtension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.evenExtension_coefficient_fixed
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.evenExtension_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.normal_hecke
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.normal_hecke" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.exceptional_hecke
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.exceptional_hecke" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.exceptional_normal
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.exceptional_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.exceptional_period
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.exceptional_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.scalar_irreducible
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.scalar_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.two_irreducible
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.two_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.principal_unique_label
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.principal_unique_label" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.ambientExtension_inl
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.ambientExtension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.ambientExtension_irreducible
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.ambientExtension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.automorphismExtension_irreducible
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.automorphismExtension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner_character
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.upperCharacter_value
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.upperCharacter_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.upperCharacter_inner
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.upperCharacter_inner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.two_character_automorphism_fixed
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.two_character_automorphism_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.upperCharacter_coefficient_return
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.upperCharacter_coefficient_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_inl
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_irreducible
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven_irreducible
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_value
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_inner
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_inner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_coefficient_fixed
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.true_even_coefficient_fixed
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.true_even_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.odd_returnLine_false_eq_one
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.odd_returnLine_false_eq_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.false_odd_coefficient_fixed
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.false_odd_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterGammaCanonicalRawPairingR28.canonical_raw_pairing
  unless declaration.toString == "Feit.CarterGammaCanonicalRawPairingR28.canonical_raw_pairing" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositionCanonicalRawPairingR28.opposition_raw_pairing
  unless declaration.toString == "Feit.CarterOppositionCanonicalRawPairingR28.opposition_raw_pairing" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEvenUpperLowerReturnR28.extension_fixes_same_zeta
  unless declaration.toString == "Feit.G2OriginalEvenUpperLowerReturnR28.extension_fixes_same_zeta" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalEvenUpperLowerReturnR28.exists_same_even_return
  unless declaration.toString == "Feit.G2OriginalEvenUpperLowerReturnR28.exists_same_even_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalRationalFieldsR28.principal_character_field_eq_bot
  unless declaration.toString == "Feit.G2OriginalPrincipalRationalFieldsR28.principal_character_field_eq_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_eq_bot
  unless declaration.toString == "Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_eq_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_le
  unless declaration.toString == "Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_le" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalConstituentFieldR28.constituent_field_le
  unless declaration.toString == "Feit.CarterOriginalConstituentFieldR28.constituent_field_le" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalPrescribedConstituentFieldR28.quadratic_field_conclusion
  unless declaration.toString == "Feit.CarterOriginalPrescribedConstituentFieldR28.quadratic_field_conclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
  unless declaration.toString == "Feit.CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckeOriginalProjectorCoefficientFixedR28.SplitCentralIdempotentDescent
  unless declaration.toString == "Feit.HeckeOriginalProjectorCoefficientFixedR28.SplitCentralIdempotentDescent" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPair
  unless declaration.toString == "Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPairSymm
  unless declaration.toString == "Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPairSymm" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput
  unless declaration.toString == "Feit.ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput" do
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
  let declaration := `Feit.CyclicLeviFieldInductionR28.fieldUnit
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.fieldUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.extension
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.restrictionEquiv
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.restrictionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.coinductionEquiv
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.coinductionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFieldInductionR28.inductionEquiv
  unless declaration.toString == "Feit.CyclicLeviFieldInductionR28.inductionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviCharacterLineR28.sourceCharacter
  unless declaration.toString == "Feit.CyclicLeviCharacterLineR28.sourceCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviCharacterLineR28.lowerCharacter
  unless declaration.toString == "Feit.CyclicLeviCharacterLineR28.lowerCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.normalInverse
  unless declaration.toString == "Feit.CommutantAmbientImageR28.normalInverse" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.componentMap
  unless declaration.toString == "Feit.CommutantAmbientImageR28.componentMap" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.image
  unless declaration.toString == "Feit.CommutantAmbientImageR28.image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantAmbientImageR28.componentEquiv
  unless declaration.toString == "Feit.CommutantAmbientImageR28.componentEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.embedding
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.lower
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.originalEquiv
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.originalEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFixedThreeR28.originalPsi
  unless declaration.toString == "Feit.G2OriginalFixedThreeR28.originalPsi" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.lower
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.element
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.element" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.lowerEquiv
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.lowerEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalTrivialLowerR28.beta
  unless declaration.toString == "Feit.G2OriginalTrivialLowerR28.beta" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.permutationUnits
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.permutationUnits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.normalAction
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.normalAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.normalRepresentation
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.normalRepresentation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalFlagOperatorsR28.exceptionalUnit
  unless declaration.toString == "Feit.G2OriginalFlagOperatorsR28.exceptionalUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.iUnit
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.iUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.iLine
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.iLine" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.iResponse
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.iResponse" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.inverseILine
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.inverseILine" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalEvenTwistR28.evenExtension
  unless declaration.toString == "Feit.G2PrincipalEvenTwistR28.evenExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.FlagGeometry
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.FlagGeometry" do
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
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.Flag
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.Flag" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.normal
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.exceptionalUnit
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.exceptionalUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.complexFlag
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.complexFlag" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.Principal
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.Principal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.ScalarSpace
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.ScalarSpace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.scalarNormal
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.scalarNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.twoNormal
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.twoNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.PrimitiveRecognition
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.PrimitiveRecognition" do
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
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.AutomorphismRecognition
  unless declaration.toString == "Feit.G2OriginalPrincipalInterfacesR28.AutomorphismRecognition" do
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
  let declaration := `Feit.G2OriginalPrincipalUpperR28.Space
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.Space" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.ambientExtension
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.ambientExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.automorphismExtension
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.automorphismExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.upperCharacter
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.upperCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.quotientReturn
  unless declaration.toString == "Feit.G2OriginalPrincipalUpperR28.quotientReturn" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.ambientEven
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.ambientEven" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter
  unless declaration.toString == "Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterGammaCanonicalRawPairingR28.carrierFintype
  unless declaration.toString == "Feit.CarterGammaCanonicalRawPairingR28.carrierFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositionCanonicalRawPairingR28.carrierFintype
  unless declaration.toString == "Feit.CarterOppositionCanonicalRawPairingR28.carrierFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckePrescribedSplittingInputR28.ComponentEmbedding
  unless declaration.toString == "Feit.HeckePrescribedSplittingInputR28.ComponentEmbedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckePrescribedSplittingInputR28.NoExceptionalComponents
  unless declaration.toString == "Feit.HeckePrescribedSplittingInputR28.NoExceptionalComponents" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckePrescribedSplittingInputR28.G2ParameterParity
  unless declaration.toString == "Feit.HeckePrescribedSplittingInputR28.G2ParameterParity" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckePrescribedSplittingInputR28.WeylParameterScope
  unless declaration.toString == "Feit.HeckePrescribedSplittingInputR28.WeylParameterScope" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckePrescribedSplittingInputR28.quadraticField
  unless declaration.toString == "Feit.HeckePrescribedSplittingInputR28.quadraticField" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckePrescribedSplittingInputR28.SplitModel
  unless declaration.toString == "Feit.HeckePrescribedSplittingInputR28.SplitModel" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckePrescribedSplittingInputR28.PrescribedSplittingInput
  unless declaration.toString == "Feit.HeckePrescribedSplittingInputR28.PrescribedSplittingInput" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.HeckeOriginalProjectorCoefficientFixedR28, `Feit.HeckeOriginalConstituentCoefficientFixedR28, `Feit.ComplexIntegralFixedFieldInputR28, `Feit.CyclicLeviFieldInductionR28, `Feit.CyclicLeviFieldResponseR28, `Feit.CyclicLeviCharacterLineR28, `Feit.CommutantAmbientImageR28, `Feit.TwistedFixedPointCommutantR28, `Feit.G2OriginalLangPropernessR28, `Feit.G2OriginalOddLangReturnR28, `Feit.G2OriginalOddUpperLowerReturnR28, `Feit.G2OriginalFixedThreeR28, `Feit.G2OriginalTrivialLowerR28, `Feit.G2OriginalFlagOperatorsR28, `Feit.G2PrincipalEvenTwistR28, `Feit.G2OriginalPrincipalInterfacesR28, `Feit.G2OriginalPrincipalUpperR28, `Feit.G2OriginalPrincipalEvenUpperR28, `Feit.CarterGammaCanonicalRawPairingR28, `Feit.CarterOppositionCanonicalRawPairingR28, `Feit.G2OriginalEvenUpperLowerReturnR28, `Feit.G2OriginalPrincipalRationalFieldsR28, `Feit.HeckePrescribedSplittingInputR28, `Feit.CarterOriginalConstituentFieldR28, `Feit.CarterOriginalPrescribedConstituentFieldR28] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeOriginalProjectorCoefficientFixedR28.exists_common_projector
feit_report_type Feit.HeckeOriginalProjectorCoefficientFixedR28.exists_common_projector
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeOriginalConstituentCoefficientFixedR28.character_fixed_of_projector
feit_report_type Feit.HeckeOriginalConstituentCoefficientFixedR28.character_fixed_of_projector
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeOriginalConstituentCoefficientFixedR28.component_character
feit_report_type Feit.HeckeOriginalConstituentCoefficientFixedR28.component_character
feit_assert_no_direct_conclusion_hypothesis Feit.ComplexIntegralFixedFieldInputR28.character_field_le
feit_report_type Feit.ComplexIntegralFixedFieldInputR28.character_field_le
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CyclicLeviFieldInductionR28 `Feit.CyclicLeviFieldInductionR28.action_one
  unless declaration.toString == "_private.Feit.CyclicLeviFieldInductionR28.0.Feit.CyclicLeviFieldInductionR28.action_one" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.inflated_covariance
feit_report_type Feit.CyclicLeviFieldInductionR28.inflated_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.field_value
feit_report_type Feit.CyclicLeviFieldInductionR28.field_value
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.field_raw_value
feit_report_type Feit.CyclicLeviFieldInductionR28.field_raw_value
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.field_pow_value
feit_report_type Feit.CyclicLeviFieldInductionR28.field_pow_value
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.field_period
feit_report_type Feit.CyclicLeviFieldInductionR28.field_period
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.field_conjugation
feit_report_type Feit.CyclicLeviFieldInductionR28.field_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.extension_inl
feit_report_type Feit.CyclicLeviFieldInductionR28.extension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.extension_generator
feit_report_type Feit.CyclicLeviFieldInductionR28.extension_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.inflation_restriction
feit_report_type Feit.CyclicLeviFieldInductionR28.inflation_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.restrictionEquiv_apply
feit_report_type Feit.CyclicLeviFieldInductionR28.restrictionEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.restriction_normal
feit_report_type Feit.CyclicLeviFieldInductionR28.restriction_normal
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.restriction_generator
feit_report_type Feit.CyclicLeviFieldInductionR28.restriction_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldInductionR28.inductionEquiv_apply
feit_report_type Feit.CyclicLeviFieldInductionR28.inductionEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFieldResponseR28.exists_return
feit_report_type Feit.CyclicLeviFieldResponseR28.exists_return
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviCharacterLineR28.line_unique
feit_report_type Feit.CyclicLeviCharacterLineR28.line_unique
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantAmbientImageR28.componentMap_apply
feit_report_type Feit.CommutantAmbientImageR28.componentMap_apply
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantAmbientImageR28.componentMap_injective
feit_report_type Feit.CommutantAmbientImageR28.componentMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantAmbientImageR28.componentEquiv_value
feit_report_type Feit.CommutantAmbientImageR28.componentEquiv_value
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantAmbientImageR28.range_eq_projector
feit_report_type Feit.CommutantAmbientImageR28.range_eq_projector
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantAmbientImageR28.mem_image_iff
feit_report_type Feit.CommutantAmbientImageR28.mem_image_iff
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantAmbientImageR28.image_character
feit_report_type Feit.CommutantAmbientImageR28.image_character
feit_assert_no_direct_conclusion_hypothesis Feit.TwistedFixedPointCommutantR28.fixed_point_commutes
feit_report_type Feit.TwistedFixedPointCommutantR28.fixed_point_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLangPropernessR28.order_polynomial_large
feit_report_type Feit.G2OriginalLangPropernessR28.order_polynomial_large
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLangPropernessR28.lower_lt_normal
feit_report_type Feit.G2OriginalLangPropernessR28.lower_lt_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalLangPropernessR28.carrier_lt_top
feit_report_type Feit.G2OriginalLangPropernessR28.carrier_lt_top
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangReturnR28.prescribed_line_return
feit_report_type Feit.G2OriginalOddLangReturnR28.prescribed_line_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangReturnR28.beta_coefficient_fixed
feit_report_type Feit.G2OriginalOddLangReturnR28.beta_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangReturnR28.same_line_return
feit_report_type Feit.G2OriginalOddLangReturnR28.same_line_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddUpperLowerReturnR28.extension_fixes_same_zeta
feit_report_type Feit.G2OriginalOddUpperLowerReturnR28.extension_fixes_same_zeta
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddUpperLowerReturnR28.same_upper_return
feit_report_type Feit.G2OriginalOddUpperLowerReturnR28.same_upper_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddUpperLowerReturnR28.exists_same_upper_return
feit_report_type Feit.G2OriginalOddUpperLowerReturnR28.exists_same_upper_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedThreeR28.embedding_injective
feit_report_type Feit.G2OriginalFixedThreeR28.embedding_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedThreeR28.lower_card
feit_report_type Feit.G2OriginalFixedThreeR28.lower_card
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedThreeR28.lower_fixed
feit_report_type Feit.G2OriginalFixedThreeR28.lower_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedThreeR28.lower_commutative
feit_report_type Feit.G2OriginalFixedThreeR28.lower_commutative
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedThreeR28.generator_same_originalZ
feit_report_type Feit.G2OriginalFixedThreeR28.generator_same_originalZ
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedThreeR28.originalPsi_injective
feit_report_type Feit.G2OriginalFixedThreeR28.originalPsi_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedThreeR28.originalPsi_generator
feit_report_type Feit.G2OriginalFixedThreeR28.originalPsi_generator
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFixedThreeR28.originalPsi_field
feit_report_type Feit.G2OriginalFixedThreeR28.originalPsi_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.trivialLang
feit_report_type Feit.G2OriginalTrivialLowerR28.trivialLang
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.element_eq_outer
feit_report_type Feit.G2OriginalTrivialLowerR28.element_eq_outer
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.lowerEquiv_original
feit_report_type Feit.G2OriginalTrivialLowerR28.lowerEquiv_original
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.lower_card
feit_report_type Feit.G2OriginalTrivialLowerR28.lower_card
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.beta_injective
feit_report_type Feit.G2OriginalTrivialLowerR28.beta_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.beta_field
feit_report_type Feit.G2OriginalTrivialLowerR28.beta_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.beta_original
feit_report_type Feit.G2OriginalTrivialLowerR28.beta_original
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.same_carrier_line
feit_report_type Feit.G2OriginalTrivialLowerR28.same_carrier_line
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.beta_coefficient_fixed
feit_report_type Feit.G2OriginalTrivialLowerR28.beta_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.same_line_fixed
feit_report_type Feit.G2OriginalTrivialLowerR28.same_line_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.lower_lt_normal
feit_report_type Feit.G2OriginalTrivialLowerR28.lower_lt_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalTrivialLowerR28.carrier_lt_top
feit_report_type Feit.G2OriginalTrivialLowerR28.carrier_lt_top
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.kernel_conjugation
feit_report_type Feit.G2OriginalFlagOperatorsR28.kernel_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.kernel_intertwining
feit_report_type Feit.G2OriginalFlagOperatorsR28.kernel_intertwining
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.flag_covariance
feit_report_type Feit.G2OriginalFlagOperatorsR28.flag_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.flag_power_mk
feit_report_type Feit.G2OriginalFlagOperatorsR28.flag_power_mk
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.flag_period
feit_report_type Feit.G2OriginalFlagOperatorsR28.flag_period
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.flag_conjugation
feit_report_type Feit.G2OriginalFlagOperatorsR28.flag_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.exceptional_period
feit_report_type Feit.G2OriginalFlagOperatorsR28.exceptional_period
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.exceptional_normal_conjugation
feit_report_type Feit.G2OriginalFlagOperatorsR28.exceptional_normal_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.normal_hecke_commutation
feit_report_type Feit.G2OriginalFlagOperatorsR28.normal_hecke_commutation
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalFlagOperatorsR28.exceptional_generator_swap
feit_report_type Feit.G2OriginalFlagOperatorsR28.exceptional_generator_swap
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.iUnit_even_period
feit_report_type Feit.G2PrincipalEvenTwistR28.iUnit_even_period
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.iLine_generator
feit_report_type Feit.G2PrincipalEvenTwistR28.iLine_generator
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.iResponse_value
feit_report_type Feit.G2PrincipalEvenTwistR28.iResponse_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.returnLine_false_eq_response
feit_report_type Feit.G2PrincipalEvenTwistR28.returnLine_false_eq_response
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.returnLine_true_eq_one
feit_report_type Feit.G2PrincipalEvenTwistR28.returnLine_true_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.inverseILine_inl
feit_report_type Feit.G2PrincipalEvenTwistR28.inverseILine_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.evenExtension_inl
feit_report_type Feit.G2PrincipalEvenTwistR28.evenExtension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.evenExtension_generator
feit_report_type Feit.G2PrincipalEvenTwistR28.evenExtension_generator
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.evenExtension_irreducible
feit_report_type Feit.G2PrincipalEvenTwistR28.evenExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalEvenTwistR28.evenExtension_coefficient_fixed
feit_report_type Feit.G2PrincipalEvenTwistR28.evenExtension_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalInterfacesR28.normal_hecke
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.normal_hecke
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalInterfacesR28.exceptional_hecke
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.exceptional_hecke
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalInterfacesR28.exceptional_normal
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.exceptional_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalInterfacesR28.exceptional_period
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.exceptional_period
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalInterfacesR28.scalar_irreducible
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.scalar_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalInterfacesR28.two_irreducible
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.two_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalInterfacesR28.principal_unique_label
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.principal_unique_label
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalUpperR28.ambientExtension_inl
feit_report_type Feit.G2OriginalPrincipalUpperR28.ambientExtension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalUpperR28.ambientExtension_irreducible
feit_report_type Feit.G2OriginalPrincipalUpperR28.ambientExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalUpperR28.automorphismExtension_irreducible
feit_report_type Feit.G2OriginalPrincipalUpperR28.automorphismExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner
feit_report_type Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner_character
feit_report_type Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner_character
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalUpperR28.upperCharacter_value
feit_report_type Feit.G2OriginalPrincipalUpperR28.upperCharacter_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalUpperR28.upperCharacter_inner
feit_report_type Feit.G2OriginalPrincipalUpperR28.upperCharacter_inner
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalUpperR28.two_character_automorphism_fixed
feit_report_type Feit.G2OriginalPrincipalUpperR28.two_character_automorphism_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalUpperR28.upperCharacter_coefficient_return
feit_report_type Feit.G2OriginalPrincipalUpperR28.upperCharacter_coefficient_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_inl
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_irreducible
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven_irreducible
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_value
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_inner
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_inner
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_coefficient_fixed
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalEvenUpperR28.true_even_coefficient_fixed
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.true_even_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalEvenUpperR28.odd_returnLine_false_eq_one
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.odd_returnLine_false_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalEvenUpperR28.false_odd_coefficient_fixed
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.false_odd_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.CarterGammaCanonicalRawPairingR28.canonical_raw_pairing
feit_report_type Feit.CarterGammaCanonicalRawPairingR28.canonical_raw_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositionCanonicalRawPairingR28.opposition_raw_pairing
feit_report_type Feit.CarterOppositionCanonicalRawPairingR28.opposition_raw_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEvenUpperLowerReturnR28.extension_fixes_same_zeta
feit_report_type Feit.G2OriginalEvenUpperLowerReturnR28.extension_fixes_same_zeta
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalEvenUpperLowerReturnR28.exists_same_even_return
feit_report_type Feit.G2OriginalEvenUpperLowerReturnR28.exists_same_even_return
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalRationalFieldsR28.principal_character_field_eq_bot
feit_report_type Feit.G2OriginalPrincipalRationalFieldsR28.principal_character_field_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_eq_bot
feit_report_type Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_le
feit_report_type Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalConstituentFieldR28.constituent_field_le
feit_report_type Feit.CarterOriginalConstituentFieldR28.constituent_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalPrescribedConstituentFieldR28.quadratic_field_conclusion
feit_report_type Feit.CarterOriginalPrescribedConstituentFieldR28.quadratic_field_conclusion
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
feit_report_type Feit.CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
feit_report_type Feit.HeckeOriginalProjectorCoefficientFixedR28.SplitCentralIdempotentDescent
feit_report_type Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPair
feit_report_type Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPairSymm
feit_report_type Feit.ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput
feit_report_type Feit.CyclicLeviFieldInductionR28.fieldUnit
feit_report_type Feit.CyclicLeviFieldInductionR28.extension
feit_report_type Feit.CyclicLeviFieldInductionR28.restrictionEquiv
feit_report_type Feit.CyclicLeviFieldInductionR28.coinductionEquiv
feit_report_type Feit.CyclicLeviFieldInductionR28.inductionEquiv
feit_report_type Feit.CyclicLeviCharacterLineR28.sourceCharacter
feit_report_type Feit.CyclicLeviCharacterLineR28.lowerCharacter
feit_report_type Feit.CommutantAmbientImageR28.normalInverse
feit_report_type Feit.CommutantAmbientImageR28.componentMap
feit_report_type Feit.CommutantAmbientImageR28.image
feit_report_type Feit.CommutantAmbientImageR28.componentEquiv
feit_report_type Feit.G2OriginalFixedThreeR28.embedding
feit_report_type Feit.G2OriginalFixedThreeR28.lower
feit_report_type Feit.G2OriginalFixedThreeR28.originalEquiv
feit_report_type Feit.G2OriginalFixedThreeR28.originalPsi
feit_report_type Feit.G2OriginalTrivialLowerR28.lower
feit_report_type Feit.G2OriginalTrivialLowerR28.element
feit_report_type Feit.G2OriginalTrivialLowerR28.lowerEquiv
feit_report_type Feit.G2OriginalTrivialLowerR28.beta
feit_report_type Feit.G2OriginalFlagOperatorsR28.permutationUnits
feit_report_type Feit.G2OriginalFlagOperatorsR28.normalAction
feit_report_type Feit.G2OriginalFlagOperatorsR28.normalRepresentation
feit_report_type Feit.G2OriginalFlagOperatorsR28.exceptionalUnit
feit_report_type Feit.G2PrincipalEvenTwistR28.iUnit
feit_report_type Feit.G2PrincipalEvenTwistR28.iLine
feit_report_type Feit.G2PrincipalEvenTwistR28.iResponse
feit_report_type Feit.G2PrincipalEvenTwistR28.inverseILine
feit_report_type Feit.G2PrincipalEvenTwistR28.evenExtension
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.FlagGeometry
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.Flag
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.normal
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.exceptionalUnit
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.complexFlag
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.Principal
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.ScalarSpace
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.scalarNormal
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.twoNormal
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.PrimitiveRecognition
feit_report_type Feit.G2OriginalPrincipalInterfacesR28.AutomorphismRecognition
feit_report_type Feit.G2OriginalPrincipalUpperR28.Space
feit_report_type Feit.G2OriginalPrincipalUpperR28.ambientExtension
feit_report_type Feit.G2OriginalPrincipalUpperR28.automorphismExtension
feit_report_type Feit.G2OriginalPrincipalUpperR28.upperCharacter
feit_report_type Feit.G2OriginalPrincipalUpperR28.quotientReturn
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.ambientEven
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven
feit_report_type Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter
feit_report_type Feit.CarterGammaCanonicalRawPairingR28.carrierFintype
feit_report_type Feit.CarterOppositionCanonicalRawPairingR28.carrierFintype
feit_report_type Feit.HeckePrescribedSplittingInputR28.ComponentEmbedding
feit_report_type Feit.HeckePrescribedSplittingInputR28.NoExceptionalComponents
feit_report_type Feit.HeckePrescribedSplittingInputR28.G2ParameterParity
feit_report_type Feit.HeckePrescribedSplittingInputR28.WeylParameterScope
feit_report_type Feit.HeckePrescribedSplittingInputR28.quadraticField
feit_report_type Feit.HeckePrescribedSplittingInputR28.SplitModel
feit_report_type Feit.HeckePrescribedSplittingInputR28.PrescribedSplittingInput
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeOriginalProjectorCoefficientFixedR28.SplitCentralIdempotentDescent"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeOriginalProjectorCoefficientFixedR28.SplitCentralIdempotentDescent
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeOriginalProjectorCoefficientFixedR28.SplitCentralIdempotentDescent"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPair"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPair
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPair"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPairSymm"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPairSymm
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPairSymm"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLeviFieldInductionR28.fieldUnit"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLeviFieldInductionR28.fieldUnit
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLeviFieldInductionR28.fieldUnit"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLeviFieldInductionR28.extension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLeviFieldInductionR28.extension
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLeviFieldInductionR28.extension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLeviFieldInductionR28.restrictionEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLeviFieldInductionR28.restrictionEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLeviFieldInductionR28.restrictionEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLeviFieldInductionR28.coinductionEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLeviFieldInductionR28.coinductionEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLeviFieldInductionR28.coinductionEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLeviFieldInductionR28.inductionEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLeviFieldInductionR28.inductionEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLeviFieldInductionR28.inductionEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLeviCharacterLineR28.sourceCharacter"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLeviCharacterLineR28.sourceCharacter
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLeviCharacterLineR28.sourceCharacter"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicLeviCharacterLineR28.lowerCharacter"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicLeviCharacterLineR28.lowerCharacter
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicLeviCharacterLineR28.lowerCharacter"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CommutantAmbientImageR28.normalInverse"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CommutantAmbientImageR28.normalInverse
run_cmd do
  logInfo "FEIT_BODY_END Feit.CommutantAmbientImageR28.normalInverse"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CommutantAmbientImageR28.componentMap"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CommutantAmbientImageR28.componentMap
run_cmd do
  logInfo "FEIT_BODY_END Feit.CommutantAmbientImageR28.componentMap"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CommutantAmbientImageR28.image"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CommutantAmbientImageR28.image
run_cmd do
  logInfo "FEIT_BODY_END Feit.CommutantAmbientImageR28.image"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CommutantAmbientImageR28.componentEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CommutantAmbientImageR28.componentEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.CommutantAmbientImageR28.componentEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedThreeR28.embedding"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedThreeR28.embedding
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedThreeR28.embedding"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedThreeR28.lower"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedThreeR28.lower
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedThreeR28.lower"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedThreeR28.originalEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedThreeR28.originalEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedThreeR28.originalEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFixedThreeR28.originalPsi"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFixedThreeR28.originalPsi
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFixedThreeR28.originalPsi"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalTrivialLowerR28.lower"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalTrivialLowerR28.lower
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalTrivialLowerR28.lower"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalTrivialLowerR28.element"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalTrivialLowerR28.element
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalTrivialLowerR28.element"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalTrivialLowerR28.lowerEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalTrivialLowerR28.lowerEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalTrivialLowerR28.lowerEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalTrivialLowerR28.beta"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalTrivialLowerR28.beta
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalTrivialLowerR28.beta"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFlagOperatorsR28.permutationUnits"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFlagOperatorsR28.permutationUnits
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFlagOperatorsR28.permutationUnits"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFlagOperatorsR28.normalAction"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFlagOperatorsR28.normalAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFlagOperatorsR28.normalAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFlagOperatorsR28.normalRepresentation"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFlagOperatorsR28.normalRepresentation
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFlagOperatorsR28.normalRepresentation"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalFlagOperatorsR28.exceptionalUnit"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalFlagOperatorsR28.exceptionalUnit
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalFlagOperatorsR28.exceptionalUnit"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalEvenTwistR28.iUnit"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalEvenTwistR28.iUnit
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalEvenTwistR28.iUnit"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalEvenTwistR28.iLine"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalEvenTwistR28.iLine
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalEvenTwistR28.iLine"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalEvenTwistR28.iResponse"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalEvenTwistR28.iResponse
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalEvenTwistR28.iResponse"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalEvenTwistR28.inverseILine"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalEvenTwistR28.inverseILine
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalEvenTwistR28.inverseILine"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalEvenTwistR28.evenExtension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalEvenTwistR28.evenExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalEvenTwistR28.evenExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.FlagGeometry"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.FlagGeometry
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.FlagGeometry"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.Flag"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.Flag
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.Flag"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.normal"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.normal
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.normal"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.exceptionalUnit"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.exceptionalUnit
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.exceptionalUnit"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.complexFlag"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.complexFlag
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.complexFlag"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.Principal"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.Principal
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.Principal"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.ScalarSpace"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.ScalarSpace
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.ScalarSpace"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.scalarNormal"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.scalarNormal
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.scalarNormal"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.twoNormal"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.twoNormal
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.twoNormal"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.PrimitiveRecognition"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.PrimitiveRecognition
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.PrimitiveRecognition"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalInterfacesR28.AutomorphismRecognition"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalInterfacesR28.AutomorphismRecognition
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalInterfacesR28.AutomorphismRecognition"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalUpperR28.Space"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalUpperR28.Space
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalUpperR28.Space"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalUpperR28.ambientExtension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalUpperR28.ambientExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalUpperR28.ambientExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalUpperR28.automorphismExtension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalUpperR28.automorphismExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalUpperR28.automorphismExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalUpperR28.upperCharacter"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalUpperR28.upperCharacter
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalUpperR28.upperCharacter"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalUpperR28.quotientReturn"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalUpperR28.quotientReturn
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalUpperR28.quotientReturn"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalEvenUpperR28.ambientEven"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalEvenUpperR28.ambientEven
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalEvenUpperR28.ambientEven"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterGammaCanonicalRawPairingR28.carrierFintype"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterGammaCanonicalRawPairingR28.carrierFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterGammaCanonicalRawPairingR28.carrierFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOppositionCanonicalRawPairingR28.carrierFintype"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOppositionCanonicalRawPairingR28.carrierFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOppositionCanonicalRawPairingR28.carrierFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckePrescribedSplittingInputR28.ComponentEmbedding"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckePrescribedSplittingInputR28.ComponentEmbedding
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckePrescribedSplittingInputR28.ComponentEmbedding"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckePrescribedSplittingInputR28.NoExceptionalComponents"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckePrescribedSplittingInputR28.NoExceptionalComponents
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckePrescribedSplittingInputR28.NoExceptionalComponents"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckePrescribedSplittingInputR28.G2ParameterParity"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckePrescribedSplittingInputR28.G2ParameterParity
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckePrescribedSplittingInputR28.G2ParameterParity"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckePrescribedSplittingInputR28.WeylParameterScope"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckePrescribedSplittingInputR28.WeylParameterScope
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckePrescribedSplittingInputR28.WeylParameterScope"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckePrescribedSplittingInputR28.quadraticField"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckePrescribedSplittingInputR28.quadraticField
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckePrescribedSplittingInputR28.quadraticField"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckePrescribedSplittingInputR28.SplitModel"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckePrescribedSplittingInputR28.SplitModel
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckePrescribedSplittingInputR28.SplitModel"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckePrescribedSplittingInputR28.PrescribedSplittingInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckePrescribedSplittingInputR28.PrescribedSplittingInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckePrescribedSplittingInputR28.PrescribedSplittingInput"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.scalar_irreducible
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses _ => do
      let mut binderCount : Nat := 0
      for hypothesis in hypotheses do
        let localDeclaration ← hypothesis.fvarId!.getDecl
        if localDeclaration.userName == `R then
          binderCount := binderCount + 1
          withOptions (fun options => options.setBool `pp.explicit false) do
            logInfo m!"FEIT_BINDER_TYPE {declaration} R: {localDeclaration.type}"
      unless binderCount == 1 do
        throwError "Expected exactly one R binder on {declaration}; found {binderCount}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalInterfacesR28.two_irreducible
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses _ => do
      let mut binderCount : Nat := 0
      for hypothesis in hypotheses do
        let localDeclaration ← hypothesis.fvarId!.getDecl
        if localDeclaration.userName == `R then
          binderCount := binderCount + 1
          withOptions (fun options => options.setBool `pp.explicit false) do
            logInfo m!"FEIT_BINDER_TYPE {declaration} R: {localDeclaration.type}"
      unless binderCount == 1 do
        throwError "Expected exactly one R binder on {declaration}; found {binderCount}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalUpperR28.two_character_automorphism_fixed
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses _ => do
      let mut binderCount : Nat := 0
      for hypothesis in hypotheses do
        let localDeclaration ← hypothesis.fvarId!.getDecl
        if localDeclaration.userName == `A then
          binderCount := binderCount + 1
          withOptions (fun options => options.setBool `pp.explicit false) do
            logInfo m!"FEIT_BINDER_TYPE {declaration} A: {localDeclaration.type}"
      unless binderCount == 1 do
        throwError "Expected exactly one A binder on {declaration}; found {binderCount}"
run_cmd do
  let declaration := `Feit.CarterGammaCanonicalRawPairingR28.canonical_raw_pairing
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses _ => do
      let mut binderCount : Nat := 0
      for hypothesis in hypotheses do
        let localDeclaration ← hypothesis.fvarId!.getDecl
        if localDeclaration.userName == `hext then
          binderCount := binderCount + 1
          withOptions (fun options => options.setBool `pp.explicit false) do
            logInfo m!"FEIT_BINDER_TYPE {declaration} hext: {localDeclaration.type}"
      unless binderCount == 1 do
        throwError "Expected exactly one hext binder on {declaration}; found {binderCount}"
run_cmd do
  let declaration := `Feit.CarterOppositionCanonicalRawPairingR28.opposition_raw_pairing
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses _ => do
      let mut binderCount : Nat := 0
      for hypothesis in hypotheses do
        let localDeclaration ← hypothesis.fvarId!.getDecl
        if localDeclaration.userName == `hext then
          binderCount := binderCount + 1
          withOptions (fun options => options.setBool `pp.explicit false) do
            logInfo m!"FEIT_BINDER_TYPE {declaration} hext: {localDeclaration.type}"
      unless binderCount == 1 do
        throwError "Expected exactly one hext binder on {declaration}; found {binderCount}"
feit_assert_only_standard_axioms Feit.HeckeOriginalProjectorCoefficientFixedR28.exists_common_projector
feit_assert_only_standard_axioms Feit.HeckeOriginalConstituentCoefficientFixedR28.character_fixed_of_projector
feit_assert_only_standard_axioms Feit.HeckeOriginalConstituentCoefficientFixedR28.component_character
feit_assert_only_standard_axioms Feit.ComplexIntegralFixedFieldInputR28.character_field_le
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CyclicLeviFieldInductionR28 `Feit.CyclicLeviFieldInductionR28.action_one
  unless declaration.toString == "_private.Feit.CyclicLeviFieldInductionR28.0.Feit.CyclicLeviFieldInductionR28.action_one" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.inflated_covariance
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.field_value
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.field_raw_value
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.field_pow_value
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.field_period
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.field_conjugation
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.extension_inl
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.extension_generator
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.inflation_restriction
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.restrictionEquiv_apply
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.restriction_normal
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.restriction_generator
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.inductionEquiv_apply
feit_assert_only_standard_axioms Feit.CyclicLeviFieldResponseR28.exists_return
feit_assert_only_standard_axioms Feit.CyclicLeviCharacterLineR28.line_unique
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.componentMap_apply
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.componentMap_injective
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.componentEquiv_value
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.range_eq_projector
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.mem_image_iff
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.image_character
feit_assert_only_standard_axioms Feit.TwistedFixedPointCommutantR28.fixed_point_commutes
feit_assert_only_standard_axioms Feit.G2OriginalLangPropernessR28.order_polynomial_large
feit_assert_only_standard_axioms Feit.G2OriginalLangPropernessR28.lower_lt_normal
feit_assert_only_standard_axioms Feit.G2OriginalLangPropernessR28.carrier_lt_top
feit_assert_only_standard_axioms Feit.G2OriginalOddLangReturnR28.prescribed_line_return
feit_assert_only_standard_axioms Feit.G2OriginalOddLangReturnR28.beta_coefficient_fixed
feit_assert_only_standard_axioms Feit.G2OriginalOddLangReturnR28.same_line_return
feit_assert_only_standard_axioms Feit.G2OriginalOddUpperLowerReturnR28.extension_fixes_same_zeta
feit_assert_only_standard_axioms Feit.G2OriginalOddUpperLowerReturnR28.same_upper_return
feit_assert_only_standard_axioms Feit.G2OriginalOddUpperLowerReturnR28.exists_same_upper_return
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.embedding_injective
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.lower_card
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.lower_fixed
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.lower_commutative
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.generator_same_originalZ
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.originalPsi_injective
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.originalPsi_generator
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.originalPsi_field
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.trivialLang
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.element_eq_outer
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.lowerEquiv_original
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.lower_card
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.beta_injective
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.beta_field
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.beta_original
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.same_carrier_line
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.beta_coefficient_fixed
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.same_line_fixed
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.lower_lt_normal
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.carrier_lt_top
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.kernel_conjugation
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.kernel_intertwining
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.flag_covariance
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.flag_power_mk
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.flag_period
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.flag_conjugation
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.exceptional_period
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.exceptional_normal_conjugation
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.normal_hecke_commutation
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.exceptional_generator_swap
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.iUnit_even_period
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.iLine_generator
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.iResponse_value
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.returnLine_false_eq_response
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.returnLine_true_eq_one
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.inverseILine_inl
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.evenExtension_inl
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.evenExtension_generator
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.evenExtension_irreducible
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.evenExtension_coefficient_fixed
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.normal_hecke
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.exceptional_hecke
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.exceptional_normal
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.exceptional_period
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.scalar_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.two_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.principal_unique_label
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.ambientExtension_inl
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.ambientExtension_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.automorphismExtension_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.automorphismExtension_inner_character
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.upperCharacter_value
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.upperCharacter_inner
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.two_character_automorphism_fixed
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.upperCharacter_coefficient_return
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_inl
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.ambientEven_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven_irreducible
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_value
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_inner
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter_coefficient_fixed
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.true_even_coefficient_fixed
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.odd_returnLine_false_eq_one
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.false_odd_coefficient_fixed
feit_assert_only_standard_axioms Feit.CarterGammaCanonicalRawPairingR28.canonical_raw_pairing
feit_assert_only_standard_axioms Feit.CarterOppositionCanonicalRawPairingR28.opposition_raw_pairing
feit_assert_only_standard_axioms Feit.G2OriginalEvenUpperLowerReturnR28.extension_fixes_same_zeta
feit_assert_only_standard_axioms Feit.G2OriginalEvenUpperLowerReturnR28.exists_same_even_return
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalRationalFieldsR28.principal_character_field_eq_bot
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_eq_bot
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalRationalFieldsR28.principal_field_le
feit_assert_only_standard_axioms Feit.CarterOriginalConstituentFieldR28.constituent_field_le
feit_assert_only_standard_axioms Feit.CarterOriginalPrescribedConstituentFieldR28.quadratic_field_conclusion
feit_assert_only_standard_axioms Feit.CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
feit_assert_only_standard_axioms Feit.HeckeOriginalProjectorCoefficientFixedR28.SplitCentralIdempotentDescent
feit_assert_only_standard_axioms Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPair
feit_assert_only_standard_axioms Feit.HeckeOriginalConstituentCoefficientFixedR28.responseInvPairSymm
feit_assert_only_standard_axioms Feit.ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.fieldUnit
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.extension
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.restrictionEquiv
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.coinductionEquiv
feit_assert_only_standard_axioms Feit.CyclicLeviFieldInductionR28.inductionEquiv
feit_assert_only_standard_axioms Feit.CyclicLeviCharacterLineR28.sourceCharacter
feit_assert_only_standard_axioms Feit.CyclicLeviCharacterLineR28.lowerCharacter
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.normalInverse
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.componentMap
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.image
feit_assert_only_standard_axioms Feit.CommutantAmbientImageR28.componentEquiv
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.embedding
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.lower
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.originalEquiv
feit_assert_only_standard_axioms Feit.G2OriginalFixedThreeR28.originalPsi
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.lower
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.element
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.lowerEquiv
feit_assert_only_standard_axioms Feit.G2OriginalTrivialLowerR28.beta
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.permutationUnits
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.normalAction
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.normalRepresentation
feit_assert_only_standard_axioms Feit.G2OriginalFlagOperatorsR28.exceptionalUnit
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.iUnit
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.iLine
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.iResponse
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.inverseILine
feit_assert_only_standard_axioms Feit.G2PrincipalEvenTwistR28.evenExtension
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.FlagGeometry
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.Flag
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.normal
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.exceptionalUnit
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.complexFlag
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.Principal
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.ScalarSpace
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.scalarNormal
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.twoNormal
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.PrimitiveRecognition
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalInterfacesR28.AutomorphismRecognition
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.Space
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.ambientExtension
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.automorphismExtension
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.upperCharacter
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalUpperR28.quotientReturn
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.ambientEven
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.automorphismEven
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalEvenUpperR28.evenCharacter
feit_assert_only_standard_axioms Feit.CarterGammaCanonicalRawPairingR28.carrierFintype
feit_assert_only_standard_axioms Feit.CarterOppositionCanonicalRawPairingR28.carrierFintype
feit_assert_only_standard_axioms Feit.HeckePrescribedSplittingInputR28.ComponentEmbedding
feit_assert_only_standard_axioms Feit.HeckePrescribedSplittingInputR28.NoExceptionalComponents
feit_assert_only_standard_axioms Feit.HeckePrescribedSplittingInputR28.G2ParameterParity
feit_assert_only_standard_axioms Feit.HeckePrescribedSplittingInputR28.WeylParameterScope
feit_assert_only_standard_axioms Feit.HeckePrescribedSplittingInputR28.quadraticField
feit_assert_only_standard_axioms Feit.HeckePrescribedSplittingInputR28.SplitModel
feit_assert_only_standard_axioms Feit.HeckePrescribedSplittingInputR28.PrescribedSplittingInput
feit_assert_module_axioms Feit.HeckeOriginalProjectorCoefficientFixedR28
feit_assert_module_axioms Feit.HeckeOriginalConstituentCoefficientFixedR28
feit_assert_module_axioms Feit.ComplexIntegralFixedFieldInputR28
feit_assert_module_axioms Feit.CyclicLeviFieldInductionR28
feit_assert_module_axioms Feit.CyclicLeviFieldResponseR28
feit_assert_module_axioms Feit.CyclicLeviCharacterLineR28
feit_assert_module_axioms Feit.CommutantAmbientImageR28
feit_assert_module_axioms Feit.TwistedFixedPointCommutantR28
feit_assert_module_axioms Feit.G2OriginalLangPropernessR28
feit_assert_module_axioms Feit.G2OriginalOddLangReturnR28
feit_assert_module_axioms Feit.G2OriginalOddUpperLowerReturnR28
feit_assert_module_axioms Feit.G2OriginalFixedThreeR28
feit_assert_module_axioms Feit.G2OriginalTrivialLowerR28
feit_assert_module_axioms Feit.G2OriginalFlagOperatorsR28
feit_assert_module_axioms Feit.G2PrincipalEvenTwistR28
feit_assert_module_axioms Feit.G2OriginalPrincipalInterfacesR28
feit_assert_module_axioms Feit.G2OriginalPrincipalUpperR28
feit_assert_module_axioms Feit.G2OriginalPrincipalEvenUpperR28
feit_assert_module_axioms Feit.CarterGammaCanonicalRawPairingR28
feit_assert_module_axioms Feit.CarterOppositionCanonicalRawPairingR28
feit_assert_module_axioms Feit.G2OriginalEvenUpperLowerReturnR28
feit_assert_module_axioms Feit.G2OriginalPrincipalRationalFieldsR28
feit_assert_module_axioms Feit.HeckePrescribedSplittingInputR28
feit_assert_module_axioms Feit.CarterOriginalConstituentFieldR28
feit_assert_module_axioms Feit.CarterOriginalPrescribedConstituentFieldR28
