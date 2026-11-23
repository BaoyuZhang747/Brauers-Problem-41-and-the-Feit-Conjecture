import Feit.AxiomGate
import Feit.CarterConnectedCentreFixedPairR28
import Feit.CarterOriginalNormalizedHeckeInputR28
import Feit.CarterOppositeLiteralSupportR28
import Feit.G2PrincipalScalarExtensionR28
import Feit.G2PrincipalParityResponseR28
import Feit.CarterGammaWholeIsotypicScalarR28
import Feit.CarterOriginalGeneratorCoefficientReturnR28
import Feit.CarterOppositionLengthR28
import Feit.G2OriginalOddLangR28

open Lean Meta Elab Command
set_option pp.maxSteps 10000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.coefficient_line_retraction
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.coefficient_line_retraction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.galois_line_retraction
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.galois_line_retraction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.ordinary_comp_value
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.ordinary_comp_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff_geometry
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff_geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff
  unless declaration.toString == "Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterConnectedCentreFixedPairR28.fixed_pair
  unless declaration.toString == "Feit.CarterConnectedCentreFixedPairR28.fixed_pair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeLiteralSupportR28 `Feit.CarterOppositeLiteralSupportR28.theta_transport_supportedUnit_eq_zero
  unless declaration.toString == "_private.Feit.CarterOppositeLiteralSupportR28.0.Feit.CarterOppositeLiteralSupportR28.theta_transport_supportedUnit_eq_zero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeLiteralSupportR28.rawCorrected_value
  unless declaration.toString == "Feit.CarterOppositeLiteralSupportR28.rawCorrected_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositeLiteralSupportR28.rawCorrected_supportedUnit_eq_zero
  unless declaration.toString == "Feit.CarterOppositeLiteralSupportR28.rawCorrected_supportedUnit_eq_zero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.projector_eq_scalarLift
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.projector_eq_scalarLift" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.swap_projector
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.swap_projector" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.normalRepresentation_apply
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.normalRepresentation_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.gamma_projector
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.gamma_projector" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.gamma_equal_commutes
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.gamma_equal_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.gamma_square_commutes
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.gamma_square_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.range_covariance
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.range_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.rationalExtension_inl
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.rationalExtension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.rationalExtension_generator
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.rationalExtension_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.complexExtension_inl
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.complexExtension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.complexExtension_generator
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.complexExtension_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.complexExtension_irreducible
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.complexExtension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.complexExtension_coefficient_fixed
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.complexExtension_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.gamma_square_normal
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.gamma_square_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.field_order
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.field_order" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.field_period
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.field_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.equalSignExtension_inl
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.equalSignExtension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.fieldExtension_inl
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.fieldExtension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.zeta3_quadratic
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.zeta3_quadratic" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.negativeThreeRoot_square
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.negativeThreeRoot_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.negativeThreeRoot_ne_zero
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.negativeThreeRoot_ne_zero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.modelRoot_square
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.modelRoot_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.modelRoot_ne_zero
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.modelRoot_ne_zero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.negativeThreeRoot_fixed
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.negativeThreeRoot_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.modelRoot_ratio
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.modelRoot_ratio" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.scalar_power_three
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.scalar_power_three" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.chosenRoot_square_power
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.chosenRoot_square_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.chosenRoot_eq_model_or_neg
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.chosenRoot_eq_model_or_neg" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.chosenRoot_ratio
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.chosenRoot_ratio" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.i_ratio_square
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.i_ratio_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.i_ratio_even
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.i_ratio_even" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.i_ratio_odd
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.i_ratio_odd" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.even_f_responses
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.even_f_responses" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.odd_f_responses
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.odd_f_responses" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.returnLine_generator_parity
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.returnLine_generator_parity" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterGammaWholeIsotypicScalarR28.postcomposition_apply
  unless declaration.toString == "Feit.CarterGammaWholeIsotypicScalarR28.postcomposition_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterGammaWholeIsotypicScalarR28.scalar_on_projector
  unless declaration.toString == "Feit.CarterGammaWholeIsotypicScalarR28.scalar_on_projector" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterGammaWholeIsotypicScalarR28.exists_whole_isotypic_scalar
  unless declaration.toString == "Feit.CarterGammaWholeIsotypicScalarR28.exists_whole_isotypic_scalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOriginalGeneratorCoefficientReturnR28 `Feit.CarterOriginalGeneratorCoefficientReturnR28.scalarExtension_id
  unless declaration.toString == "_private.Feit.CarterOriginalGeneratorCoefficientReturnR28.0.Feit.CarterOriginalGeneratorCoefficientReturnR28.scalarExtension_id" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalGeneratorCoefficientReturnR28.exists_original_generator_return
  unless declaration.toString == "Feit.CarterOriginalGeneratorCoefficientReturnR28.exists_original_generator_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositionLengthR28 `Feit.CarterOppositionLengthR28.inverse_opposition_negative
  unless declaration.toString == "_private.Feit.CarterOppositionLengthR28.0.Feit.CarterOppositionLengthR28.inverse_opposition_negative" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositionLengthR28.length_mul_opposition_add
  unless declaration.toString == "Feit.CarterOppositionLengthR28.length_mul_opposition_add" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOppositionLengthR28.length_opposition_mul_add
  unless declaration.toString == "Feit.CarterOppositionLengthR28.length_opposition_mul_add" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.imaginary_power
  unless declaration.toString == "Feit.G2OriginalOddLangR28.imaginary_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.langLower_card
  unless declaration.toString == "Feit.G2OriginalOddLangR28.langLower_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.beta_injective
  unless declaration.toString == "Feit.G2OriginalOddLangR28.beta_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.beta_field
  unless declaration.toString == "Feit.G2OriginalOddLangR28.beta_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.beta_original
  unless declaration.toString == "Feit.G2OriginalOddLangR28.beta_original" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.same_carrier_line
  unless declaration.toString == "Feit.G2OriginalOddLangR28.same_carrier_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.carrierProperties_proof
  unless declaration.toString == "Feit.G2OriginalOddLangR28.carrierProperties_proof" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.exists_original_odd_carrier
  unless declaration.toString == "Feit.G2OriginalOddLangR28.exists_original_odd_carrier" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
  unless declaration.toString == "Feit.CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput" do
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
  let declaration := `Feit.CarterOriginalNormalizedHeckeInputR28.NormalizedSupportedFamily
  unless declaration.toString == "Feit.CarterOriginalNormalizedHeckeInputR28.NormalizedSupportedFamily" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.projector
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.projector" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.ScalarSpace
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.ScalarSpace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.normalRepresentation
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.normalRepresentation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.rangeOperator
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.rangeOperator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.rationalExtension
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.rationalExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.complexExtension
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.complexExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.equalSignExtension
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.equalSignExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalScalarExtensionR28.fieldExtension
  unless declaration.toString == "Feit.G2PrincipalScalarExtensionR28.fieldExtension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.negativeThreeRoot
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.negativeThreeRoot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.modelRoot
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.modelRoot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PrincipalParityResponseR28.rootExponent
  unless declaration.toString == "Feit.G2PrincipalParityResponseR28.rootExponent" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterGammaWholeIsotypicScalarR28.postcomposition
  unless declaration.toString == "Feit.CarterGammaWholeIsotypicScalarR28.postcomposition" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.langLower
  unless declaration.toString == "Feit.G2OriginalOddLangR28.langLower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.langElement
  unless declaration.toString == "Feit.G2OriginalOddLangR28.langElement" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.langEquiv
  unless declaration.toString == "Feit.G2OriginalOddLangR28.langEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.beta
  unless declaration.toString == "Feit.G2OriginalOddLangR28.beta" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalOddLangR28.carrierProperties
  unless declaration.toString == "Feit.G2OriginalOddLangR28.carrierProperties" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.CarterConnectedCentreFixedPairR28, `Feit.CarterOriginalNormalizedHeckeInputR28, `Feit.CarterOppositeLiteralSupportR28, `Feit.G2PrincipalScalarExtensionR28, `Feit.G2PrincipalParityResponseR28, `Feit.CarterGammaWholeIsotypicScalarR28, `Feit.CarterOriginalGeneratorCoefficientReturnR28, `Feit.CarterOppositionLengthR28, `Feit.G2OriginalOddLangR28] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.coefficient_line_retraction
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.coefficient_line_retraction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.galois_line_retraction
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.galois_line_retraction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.ordinary_comp_value
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.ordinary_comp_value" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff_geometry
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff_geometry" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff
feit_report_type Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff
feit_assert_no_direct_conclusion_hypothesis Feit.CarterConnectedCentreFixedPairR28.fixed_pair
feit_report_type Feit.CarterConnectedCentreFixedPairR28.fixed_pair
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeLiteralSupportR28 `Feit.CarterOppositeLiteralSupportR28.theta_transport_supportedUnit_eq_zero
  unless declaration.toString == "_private.Feit.CarterOppositeLiteralSupportR28.0.Feit.CarterOppositeLiteralSupportR28.theta_transport_supportedUnit_eq_zero" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeLiteralSupportR28.rawCorrected_value
feit_report_type Feit.CarterOppositeLiteralSupportR28.rawCorrected_value
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositeLiteralSupportR28.rawCorrected_supportedUnit_eq_zero
feit_report_type Feit.CarterOppositeLiteralSupportR28.rawCorrected_supportedUnit_eq_zero
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.projector_eq_scalarLift
feit_report_type Feit.G2PrincipalScalarExtensionR28.projector_eq_scalarLift
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.swap_projector
feit_report_type Feit.G2PrincipalScalarExtensionR28.swap_projector
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.normalRepresentation_apply
feit_report_type Feit.G2PrincipalScalarExtensionR28.normalRepresentation_apply
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.gamma_projector
feit_report_type Feit.G2PrincipalScalarExtensionR28.gamma_projector
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.gamma_equal_commutes
feit_report_type Feit.G2PrincipalScalarExtensionR28.gamma_equal_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.gamma_square_commutes
feit_report_type Feit.G2PrincipalScalarExtensionR28.gamma_square_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.range_covariance
feit_report_type Feit.G2PrincipalScalarExtensionR28.range_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.rationalExtension_inl
feit_report_type Feit.G2PrincipalScalarExtensionR28.rationalExtension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.rationalExtension_generator
feit_report_type Feit.G2PrincipalScalarExtensionR28.rationalExtension_generator
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.complexExtension_inl
feit_report_type Feit.G2PrincipalScalarExtensionR28.complexExtension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.complexExtension_generator
feit_report_type Feit.G2PrincipalScalarExtensionR28.complexExtension_generator
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.complexExtension_irreducible
feit_report_type Feit.G2PrincipalScalarExtensionR28.complexExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.complexExtension_coefficient_fixed
feit_report_type Feit.G2PrincipalScalarExtensionR28.complexExtension_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.gamma_square_normal
feit_report_type Feit.G2PrincipalScalarExtensionR28.gamma_square_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.field_order
feit_report_type Feit.G2PrincipalScalarExtensionR28.field_order
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.field_period
feit_report_type Feit.G2PrincipalScalarExtensionR28.field_period
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.equalSignExtension_inl
feit_report_type Feit.G2PrincipalScalarExtensionR28.equalSignExtension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalScalarExtensionR28.fieldExtension_inl
feit_report_type Feit.G2PrincipalScalarExtensionR28.fieldExtension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.zeta3_quadratic
feit_report_type Feit.G2PrincipalParityResponseR28.zeta3_quadratic
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.negativeThreeRoot_square
feit_report_type Feit.G2PrincipalParityResponseR28.negativeThreeRoot_square
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.negativeThreeRoot_ne_zero
feit_report_type Feit.G2PrincipalParityResponseR28.negativeThreeRoot_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.modelRoot_square
feit_report_type Feit.G2PrincipalParityResponseR28.modelRoot_square
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.modelRoot_ne_zero
feit_report_type Feit.G2PrincipalParityResponseR28.modelRoot_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.negativeThreeRoot_fixed
feit_report_type Feit.G2PrincipalParityResponseR28.negativeThreeRoot_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.modelRoot_ratio
feit_report_type Feit.G2PrincipalParityResponseR28.modelRoot_ratio
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.scalar_power_three
feit_report_type Feit.G2PrincipalParityResponseR28.scalar_power_three
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.chosenRoot_square_power
feit_report_type Feit.G2PrincipalParityResponseR28.chosenRoot_square_power
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.chosenRoot_eq_model_or_neg
feit_report_type Feit.G2PrincipalParityResponseR28.chosenRoot_eq_model_or_neg
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.chosenRoot_ratio
feit_report_type Feit.G2PrincipalParityResponseR28.chosenRoot_ratio
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.i_ratio_square
feit_report_type Feit.G2PrincipalParityResponseR28.i_ratio_square
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.i_ratio_even
feit_report_type Feit.G2PrincipalParityResponseR28.i_ratio_even
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.i_ratio_odd
feit_report_type Feit.G2PrincipalParityResponseR28.i_ratio_odd
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.even_f_responses
feit_report_type Feit.G2PrincipalParityResponseR28.even_f_responses
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.odd_f_responses
feit_report_type Feit.G2PrincipalParityResponseR28.odd_f_responses
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalParityResponseR28.returnLine_generator_parity
feit_report_type Feit.G2PrincipalParityResponseR28.returnLine_generator_parity
feit_assert_no_direct_conclusion_hypothesis Feit.CarterGammaWholeIsotypicScalarR28.postcomposition_apply
feit_report_type Feit.CarterGammaWholeIsotypicScalarR28.postcomposition_apply
feit_assert_no_direct_conclusion_hypothesis Feit.CarterGammaWholeIsotypicScalarR28.scalar_on_projector
feit_report_type Feit.CarterGammaWholeIsotypicScalarR28.scalar_on_projector
feit_assert_no_direct_conclusion_hypothesis Feit.CarterGammaWholeIsotypicScalarR28.exists_whole_isotypic_scalar
feit_report_type Feit.CarterGammaWholeIsotypicScalarR28.exists_whole_isotypic_scalar
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOriginalGeneratorCoefficientReturnR28 `Feit.CarterOriginalGeneratorCoefficientReturnR28.scalarExtension_id
  unless declaration.toString == "_private.Feit.CarterOriginalGeneratorCoefficientReturnR28.0.Feit.CarterOriginalGeneratorCoefficientReturnR28.scalarExtension_id" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalGeneratorCoefficientReturnR28.exists_original_generator_return
feit_report_type Feit.CarterOriginalGeneratorCoefficientReturnR28.exists_original_generator_return
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositionLengthR28 `Feit.CarterOppositionLengthR28.inverse_opposition_negative
  unless declaration.toString == "_private.Feit.CarterOppositionLengthR28.0.Feit.CarterOppositionLengthR28.inverse_opposition_negative" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositionLengthR28.length_mul_opposition_add
feit_report_type Feit.CarterOppositionLengthR28.length_mul_opposition_add
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOppositionLengthR28.length_opposition_mul_add
feit_report_type Feit.CarterOppositionLengthR28.length_opposition_mul_add
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangR28.imaginary_power
feit_report_type Feit.G2OriginalOddLangR28.imaginary_power
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangR28.langLower_card
feit_report_type Feit.G2OriginalOddLangR28.langLower_card
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangR28.beta_injective
feit_report_type Feit.G2OriginalOddLangR28.beta_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangR28.beta_field
feit_report_type Feit.G2OriginalOddLangR28.beta_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangR28.beta_original
feit_report_type Feit.G2OriginalOddLangR28.beta_original
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangR28.same_carrier_line
feit_report_type Feit.G2OriginalOddLangR28.same_carrier_line
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangR28.carrierProperties_proof
feit_report_type Feit.G2OriginalOddLangR28.carrierProperties_proof
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalOddLangR28.exists_original_odd_carrier
feit_report_type Feit.G2OriginalOddLangR28.exists_original_odd_carrier
feit_report_type Feit.CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
feit_report_type Feit.CarterOriginalNormalizedHeckeInputR28.NormalizedSupportedFamily
feit_report_type Feit.G2PrincipalScalarExtensionR28.projector
feit_report_type Feit.G2PrincipalScalarExtensionR28.ScalarSpace
feit_report_type Feit.G2PrincipalScalarExtensionR28.normalRepresentation
feit_report_type Feit.G2PrincipalScalarExtensionR28.rangeOperator
feit_report_type Feit.G2PrincipalScalarExtensionR28.rationalExtension
feit_report_type Feit.G2PrincipalScalarExtensionR28.complexExtension
feit_report_type Feit.G2PrincipalScalarExtensionR28.equalSignExtension
feit_report_type Feit.G2PrincipalScalarExtensionR28.fieldExtension
feit_report_type Feit.G2PrincipalParityResponseR28.negativeThreeRoot
feit_report_type Feit.G2PrincipalParityResponseR28.modelRoot
feit_report_type Feit.G2PrincipalParityResponseR28.rootExponent
feit_report_type Feit.CarterGammaWholeIsotypicScalarR28.postcomposition
feit_report_type Feit.G2OriginalOddLangR28.langLower
feit_report_type Feit.G2OriginalOddLangR28.langElement
feit_report_type Feit.G2OriginalOddLangR28.langEquiv
feit_report_type Feit.G2OriginalOddLangR28.beta
feit_report_type Feit.G2OriginalOddLangR28.carrierProperties
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalNormalizedHeckeInputR28.NormalizedSupportedFamily"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalNormalizedHeckeInputR28.NormalizedSupportedFamily
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalNormalizedHeckeInputR28.NormalizedSupportedFamily"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalScalarExtensionR28.projector"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalScalarExtensionR28.projector
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalScalarExtensionR28.projector"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalScalarExtensionR28.ScalarSpace"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalScalarExtensionR28.ScalarSpace
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalScalarExtensionR28.ScalarSpace"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalScalarExtensionR28.normalRepresentation"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalScalarExtensionR28.normalRepresentation
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalScalarExtensionR28.normalRepresentation"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalScalarExtensionR28.rangeOperator"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalScalarExtensionR28.rangeOperator
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalScalarExtensionR28.rangeOperator"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalScalarExtensionR28.rationalExtension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalScalarExtensionR28.rationalExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalScalarExtensionR28.rationalExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalScalarExtensionR28.complexExtension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalScalarExtensionR28.complexExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalScalarExtensionR28.complexExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalScalarExtensionR28.equalSignExtension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalScalarExtensionR28.equalSignExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalScalarExtensionR28.equalSignExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalScalarExtensionR28.fieldExtension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalScalarExtensionR28.fieldExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalScalarExtensionR28.fieldExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalParityResponseR28.negativeThreeRoot"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalParityResponseR28.negativeThreeRoot
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalParityResponseR28.negativeThreeRoot"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalParityResponseR28.modelRoot"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalParityResponseR28.modelRoot
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalParityResponseR28.modelRoot"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalParityResponseR28.rootExponent"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalParityResponseR28.rootExponent
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalParityResponseR28.rootExponent"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterGammaWholeIsotypicScalarR28.postcomposition"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterGammaWholeIsotypicScalarR28.postcomposition
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterGammaWholeIsotypicScalarR28.postcomposition"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalOddLangR28.langLower"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalOddLangR28.langLower
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalOddLangR28.langLower"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalOddLangR28.langElement"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalOddLangR28.langElement
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalOddLangR28.langElement"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalOddLangR28.langEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalOddLangR28.langEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalOddLangR28.langEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalOddLangR28.beta"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalOddLangR28.beta
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalOddLangR28.beta"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OriginalOddLangR28.carrierProperties"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2OriginalOddLangR28.carrierProperties
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OriginalOddLangR28.carrierProperties"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.coefficient_line_retraction
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.coefficient_line_retraction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.galois_line_retraction
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.galois_line_retraction" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.ordinary_comp_value
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.ordinary_comp_value" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreFixedPairR28 `Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff_geometry
  unless declaration.toString == "_private.Feit.CarterConnectedCentreFixedPairR28.0.Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff_geometry" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterConnectedCentreFixedPairR28.inflated_line_iff
feit_assert_only_standard_axioms Feit.CarterConnectedCentreFixedPairR28.fixed_pair
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositeLiteralSupportR28 `Feit.CarterOppositeLiteralSupportR28.theta_transport_supportedUnit_eq_zero
  unless declaration.toString == "_private.Feit.CarterOppositeLiteralSupportR28.0.Feit.CarterOppositeLiteralSupportR28.theta_transport_supportedUnit_eq_zero" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterOppositeLiteralSupportR28.rawCorrected_value
feit_assert_only_standard_axioms Feit.CarterOppositeLiteralSupportR28.rawCorrected_supportedUnit_eq_zero
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.projector_eq_scalarLift
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.swap_projector
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.normalRepresentation_apply
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.gamma_projector
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.gamma_equal_commutes
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.gamma_square_commutes
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.range_covariance
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.rationalExtension_inl
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.rationalExtension_generator
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.complexExtension_inl
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.complexExtension_generator
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.complexExtension_irreducible
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.complexExtension_coefficient_fixed
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.gamma_square_normal
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.field_order
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.field_period
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.equalSignExtension_inl
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.fieldExtension_inl
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.zeta3_quadratic
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.negativeThreeRoot_square
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.negativeThreeRoot_ne_zero
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.modelRoot_square
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.modelRoot_ne_zero
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.negativeThreeRoot_fixed
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.modelRoot_ratio
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.scalar_power_three
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.chosenRoot_square_power
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.chosenRoot_eq_model_or_neg
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.chosenRoot_ratio
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.i_ratio_square
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.i_ratio_even
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.i_ratio_odd
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.even_f_responses
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.odd_f_responses
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.returnLine_generator_parity
feit_assert_only_standard_axioms Feit.CarterGammaWholeIsotypicScalarR28.postcomposition_apply
feit_assert_only_standard_axioms Feit.CarterGammaWholeIsotypicScalarR28.scalar_on_projector
feit_assert_only_standard_axioms Feit.CarterGammaWholeIsotypicScalarR28.exists_whole_isotypic_scalar
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOriginalGeneratorCoefficientReturnR28 `Feit.CarterOriginalGeneratorCoefficientReturnR28.scalarExtension_id
  unless declaration.toString == "_private.Feit.CarterOriginalGeneratorCoefficientReturnR28.0.Feit.CarterOriginalGeneratorCoefficientReturnR28.scalarExtension_id" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterOriginalGeneratorCoefficientReturnR28.exists_original_generator_return
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterOppositionLengthR28 `Feit.CarterOppositionLengthR28.inverse_opposition_negative
  unless declaration.toString == "_private.Feit.CarterOppositionLengthR28.0.Feit.CarterOppositionLengthR28.inverse_opposition_negative" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterOppositionLengthR28.length_mul_opposition_add
feit_assert_only_standard_axioms Feit.CarterOppositionLengthR28.length_opposition_mul_add
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.imaginary_power
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.langLower_card
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.beta_injective
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.beta_field
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.beta_original
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.same_carrier_line
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.carrierProperties_proof
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.exists_original_odd_carrier
feit_assert_only_standard_axioms Feit.CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
feit_assert_only_standard_axioms Feit.CarterOriginalNormalizedHeckeInputR28.NormalizedSupportedFamily
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.projector
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.ScalarSpace
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.normalRepresentation
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.rangeOperator
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.rationalExtension
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.complexExtension
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.equalSignExtension
feit_assert_only_standard_axioms Feit.G2PrincipalScalarExtensionR28.fieldExtension
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.negativeThreeRoot
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.modelRoot
feit_assert_only_standard_axioms Feit.G2PrincipalParityResponseR28.rootExponent
feit_assert_only_standard_axioms Feit.CarterGammaWholeIsotypicScalarR28.postcomposition
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.langLower
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.langElement
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.langEquiv
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.beta
feit_assert_only_standard_axioms Feit.G2OriginalOddLangR28.carrierProperties
feit_assert_module_axioms Feit.CarterConnectedCentreFixedPairR28
feit_assert_module_axioms Feit.CarterOriginalNormalizedHeckeInputR28
feit_assert_module_axioms Feit.CarterOppositeLiteralSupportR28
feit_assert_module_axioms Feit.G2PrincipalScalarExtensionR28
feit_assert_module_axioms Feit.G2PrincipalParityResponseR28
feit_assert_module_axioms Feit.CarterGammaWholeIsotypicScalarR28
feit_assert_module_axioms Feit.CarterOriginalGeneratorCoefficientReturnR28
feit_assert_module_axioms Feit.CarterOppositionLengthR28
feit_assert_module_axioms Feit.G2OriginalOddLangR28
