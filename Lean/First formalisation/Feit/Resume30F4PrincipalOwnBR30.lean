import Feit.AxiomGate
import Feit.ExceptionalFlagHeckeActionR29
import Feit.F4OriginalFlagOperatorsR29
import Feit.F4OriginalRationalPrimitiveR30
import Feit.F4OriginalRationalSquareExtensionR30
import Feit.F4OriginalSquareActionR30
import Feit.F4OriginalStableBlockR29
import Feit.F4QuadraticMatrixTransportR29
import Feit.F4QuadraticPrimitiveR30
import Feit.F4WholeCrossedHeckeInputR30
import Feit.MatrixProductStableBlockR30
import Feit.SplitCrossedMatrixNormalizationR30
import Feit.SplitCrossedStableBlockR30
import Feit.StableHeckeInvolutionFromSplitR30
import Feit.StableHeckeInvolutionInputR29
import Feit.StableHeckeScalarTransportR29

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.ExceptionalFlagHeckeActionR29.intertwines_of_generators
  unless declaration.toString == "Feit.ExceptionalFlagHeckeActionR29.intertwines_of_generators" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ExceptionalFlagHeckeActionR29.normal_commutes
  unless declaration.toString == "Feit.ExceptionalFlagHeckeActionR29.normal_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ExceptionalFlagHeckeActionR29.exceptional_intertwines
  unless declaration.toString == "Feit.ExceptionalFlagHeckeActionR29.exceptional_intertwines" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ExceptionalFlagHeckeActionR29.diagram_involutive
  unless declaration.toString == "Feit.ExceptionalFlagHeckeActionR29.diagram_involutive" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ExceptionalFlagHeckeActionR29.exceptional_square_commutes
  unless declaration.toString == "Feit.ExceptionalFlagHeckeActionR29.exceptional_square_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.gamma_period
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.gamma_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.gamma_covariance
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.gamma_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.coefficient_normal
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.coefficient_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.coefficient_gamma
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.coefficient_gamma" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.diagram_involution
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.diagram_involution" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.rational_intertwining
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.rational_intertwining" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.complex_rational_intertwining
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.complex_rational_intertwining" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.coefficient_rational_action
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.coefficient_rational_action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.full_tmul
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.full_tmul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.full_intertwining
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.full_intertwining" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalPrimitiveR30.rationalPrimitive_idempotent
  unless declaration.toString == "Feit.F4OriginalRationalPrimitiveR30.rationalPrimitive_idempotent" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalPrimitiveR30.exists_original_rational_primitive
  unless declaration.toString == "Feit.F4OriginalRationalPrimitiveR30.exists_original_rational_primitive" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalPrimitiveR30.exists_original_rational_square_extension
  unless declaration.toString == "Feit.F4OriginalRationalPrimitiveR30.exists_original_rational_square_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalSquareExtensionR30.square_commutant
  unless declaration.toString == "Feit.F4OriginalRationalSquareExtensionR30.square_commutant" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalSquareExtensionR30.rational_square_covariance
  unless declaration.toString == "Feit.F4OriginalRationalSquareExtensionR30.rational_square_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalSquareExtensionR30.rational_square_period
  unless declaration.toString == "Feit.F4OriginalRationalSquareExtensionR30.rational_square_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalSquareExtensionR30.extension_inl
  unless declaration.toString == "Feit.F4OriginalRationalSquareExtensionR30.extension_inl" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalSquareExtensionR30.extension_generator
  unless declaration.toString == "Feit.F4OriginalRationalSquareExtensionR30.extension_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalSquareExtensionR30.extension_irreducible
  unless declaration.toString == "Feit.F4OriginalRationalSquareExtensionR30.extension_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalSquareActionR30.tensorDiagram_involution
  unless declaration.toString == "Feit.F4OriginalSquareActionR30.tensorDiagram_involution" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalSquareActionR30.square_rational_commutes
  unless declaration.toString == "Feit.F4OriginalSquareActionR30.square_rational_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalSquareActionR30.square_full_commutes
  unless declaration.toString == "Feit.F4OriginalSquareActionR30.square_full_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalSquareActionR30.square_endomorphism_commutes
  unless declaration.toString == "Feit.F4OriginalSquareActionR30.square_endomorphism_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalSquareActionR30.principal_square_fixed
  unless declaration.toString == "Feit.F4OriginalSquareActionR30.principal_square_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalSquareActionR30.nonstable_inertia_image
  unless declaration.toString == "Feit.F4OriginalSquareActionR30.nonstable_inertia_image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalStableBlockR29.split_blockElement
  unless declaration.toString == "Feit.F4OriginalStableBlockR29.split_blockElement" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalStableBlockR29.split_rational_injective
  unless declaration.toString == "Feit.F4OriginalStableBlockR29.split_rational_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalStableBlockR29.block_original
  unless declaration.toString == "Feit.F4OriginalStableBlockR29.block_original" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalStableBlockR29.stable_factor_of_commutes
  unless declaration.toString == "Feit.F4OriginalStableBlockR29.stable_factor_of_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalStableBlockR29.exists_original_involution
  unless declaration.toString == "Feit.F4OriginalStableBlockR29.exists_original_involution" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticMatrixTransportR29.complexUnit_val
  unless declaration.toString == "Feit.F4QuadraticMatrixTransportR29.complexUnit_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticMatrixTransportR29.complexUnit_entry
  unless declaration.toString == "Feit.F4QuadraticMatrixTransportR29.complexUnit_entry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticMatrixTransportR29.complexUnit_square
  unless declaration.toString == "Feit.F4QuadraticMatrixTransportR29.complexUnit_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticMatrixTransportR29.complexUnit_entry_mem
  unless declaration.toString == "Feit.F4QuadraticMatrixTransportR29.complexUnit_entry_mem" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticMatrixTransportR29.complexUnit_entry_fixed
  unless declaration.toString == "Feit.F4QuadraticMatrixTransportR29.complexUnit_entry_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.MatrixProductStableBlockR30.single_one_mul
  unless declaration.toString == "Feit.MatrixProductStableBlockR30.single_one_mul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.MatrixProductStableBlockR30.single_mul
  unless declaration.toString == "Feit.MatrixProductStableBlockR30.single_mul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.MatrixProductStableBlockR30.single_add
  unless declaration.toString == "Feit.MatrixProductStableBlockR30.single_add" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.MatrixProductStableBlockR30.single_smul
  unless declaration.toString == "Feit.MatrixProductStableBlockR30.single_smul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.MatrixProductStableBlockR30.image_single
  unless declaration.toString == "Feit.MatrixProductStableBlockR30.image_single" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.MatrixProductStableBlockR30.inverse_fixed
  unless declaration.toString == "Feit.MatrixProductStableBlockR30.inverse_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.MatrixProductStableBlockR30.blockAutomorphism_single
  unless declaration.toString == "Feit.MatrixProductStableBlockR30.blockAutomorphism_single" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SplitCrossedMatrixNormalizationR30.exists_normalized_of_inner
  unless declaration.toString == "Feit.SplitCrossedMatrixNormalizationR30.exists_normalized_of_inner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SplitCrossedStableBlockR30.exists_normalized_block
  unless declaration.toString == "Feit.SplitCrossedStableBlockR30.exists_normalized_block" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeInvolutionFromSplitR30.input_of_split_crossed
  unless declaration.toString == "Feit.StableHeckeInvolutionFromSplitR30.input_of_split_crossed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeInvolutionInputR29.scalarDiagram_tmul
  unless declaration.toString == "Feit.StableHeckeInvolutionInputR29.scalarDiagram_tmul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.split_transfer
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.split_transfer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.tensor_diagram_transfer
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.tensor_diagram_transfer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.scalarDiagram_transfer
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.scalarDiagram_transfer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.mapProduct_single
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.mapProduct_single" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.mapUnit_square
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.mapUnit_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.inner_on_mapped_matrix
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.inner_on_mapped_matrix" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.inner_all_matrices
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.inner_all_matrices" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.gamma
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.gamma" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFlagOperatorsR29.tensorDiagram
  unless declaration.toString == "Feit.F4OriginalFlagOperatorsR29.tensorDiagram" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalPrimitiveR30.rationalPrimitive
  unless declaration.toString == "Feit.F4OriginalRationalPrimitiveR30.rationalPrimitive" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalPrimitiveR30.primitiveBaseChangeEquiv
  unless declaration.toString == "Feit.F4OriginalRationalPrimitiveR30.primitiveBaseChangeEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalRationalSquareExtensionR30.extension
  unless declaration.toString == "Feit.F4OriginalRationalSquareExtensionR30.extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalStableBlockR29.blockElement
  unless declaration.toString == "Feit.F4OriginalStableBlockR29.blockElement" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticMatrixTransportR29.quadraticField
  unless declaration.toString == "Feit.F4QuadraticMatrixTransportR29.quadraticField" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticMatrixTransportR29.complexUnit
  unless declaration.toString == "Feit.F4QuadraticMatrixTransportR29.complexUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticPrimitiveR30.quadraticPrimitive
  unless declaration.toString == "Feit.F4QuadraticPrimitiveR30.quadraticPrimitive" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticPrimitiveR30.fromRational
  unless declaration.toString == "Feit.F4QuadraticPrimitiveR30.fromRational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4QuadraticPrimitiveR30.toComplex
  unless declaration.toString == "Feit.F4QuadraticPrimitiveR30.toComplex" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4WholeCrossedHeckeInputR30.Input
  unless declaration.toString == "Feit.F4WholeCrossedHeckeInputR30.Input" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.MatrixProductStableBlockR30.blockAutomorphism
  unless declaration.toString == "Feit.MatrixProductStableBlockR30.blockAutomorphism" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeInvolutionInputR29.scalarDiagram
  unless declaration.toString == "Feit.StableHeckeInvolutionInputR29.scalarDiagram" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeInvolutionInputR29.Input
  unless declaration.toString == "Feit.StableHeckeInvolutionInputR29.Input" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.mapProduct
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.mapProduct" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.tensorTransfer
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.tensorTransfer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.StableHeckeScalarTransportR29.mapUnit
  unless declaration.toString == "Feit.StableHeckeScalarTransportR29.mapUnit" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.ExceptionalFlagHeckeActionR29, `Feit.F4OriginalFlagOperatorsR29, `Feit.F4OriginalRationalPrimitiveR30, `Feit.F4OriginalRationalSquareExtensionR30, `Feit.F4OriginalSquareActionR30, `Feit.F4OriginalStableBlockR29, `Feit.F4QuadraticMatrixTransportR29, `Feit.F4QuadraticPrimitiveR30, `Feit.F4WholeCrossedHeckeInputR30, `Feit.MatrixProductStableBlockR30, `Feit.SplitCrossedMatrixNormalizationR30, `Feit.SplitCrossedStableBlockR30, `Feit.StableHeckeInvolutionFromSplitR30, `Feit.StableHeckeInvolutionInputR29, `Feit.StableHeckeScalarTransportR29] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalFlagHeckeActionR29.intertwines_of_generators
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalFlagHeckeActionR29.normal_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalFlagHeckeActionR29.exceptional_intertwines
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalFlagHeckeActionR29.diagram_involutive
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalFlagHeckeActionR29.exceptional_square_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.gamma_period
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.gamma_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.coefficient_normal
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.coefficient_gamma
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.diagram_involution
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.rational_intertwining
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.complex_rational_intertwining
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.coefficient_rational_action
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.full_tmul
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFlagOperatorsR29.full_intertwining
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalRationalPrimitiveR30.rationalPrimitive_idempotent
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalRationalPrimitiveR30.exists_original_rational_primitive
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalRationalPrimitiveR30.exists_original_rational_square_extension
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalRationalSquareExtensionR30.square_commutant
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalRationalSquareExtensionR30.rational_square_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalRationalSquareExtensionR30.rational_square_period
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalRationalSquareExtensionR30.extension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalRationalSquareExtensionR30.extension_generator
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalRationalSquareExtensionR30.extension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSquareActionR30.tensorDiagram_involution
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSquareActionR30.square_rational_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSquareActionR30.square_full_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSquareActionR30.square_endomorphism_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSquareActionR30.principal_square_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSquareActionR30.nonstable_inertia_image
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalStableBlockR29.split_blockElement
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalStableBlockR29.split_rational_injective
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalStableBlockR29.block_original
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalStableBlockR29.stable_factor_of_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalStableBlockR29.exists_original_involution
feit_assert_no_direct_conclusion_hypothesis Feit.F4QuadraticMatrixTransportR29.complexUnit_val
feit_assert_no_direct_conclusion_hypothesis Feit.F4QuadraticMatrixTransportR29.complexUnit_entry
feit_assert_no_direct_conclusion_hypothesis Feit.F4QuadraticMatrixTransportR29.complexUnit_square
feit_assert_no_direct_conclusion_hypothesis Feit.F4QuadraticMatrixTransportR29.complexUnit_entry_mem
feit_assert_no_direct_conclusion_hypothesis Feit.F4QuadraticMatrixTransportR29.complexUnit_entry_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.MatrixProductStableBlockR30.single_one_mul
feit_assert_no_direct_conclusion_hypothesis Feit.MatrixProductStableBlockR30.single_mul
feit_assert_no_direct_conclusion_hypothesis Feit.MatrixProductStableBlockR30.single_add
feit_assert_no_direct_conclusion_hypothesis Feit.MatrixProductStableBlockR30.single_smul
feit_assert_no_direct_conclusion_hypothesis Feit.MatrixProductStableBlockR30.image_single
feit_assert_no_direct_conclusion_hypothesis Feit.MatrixProductStableBlockR30.inverse_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.MatrixProductStableBlockR30.blockAutomorphism_single
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCrossedMatrixNormalizationR30.exists_normalized_of_inner
feit_assert_no_direct_conclusion_hypothesis Feit.SplitCrossedStableBlockR30.exists_normalized_block
feit_assert_no_direct_conclusion_hypothesis Feit.StableHeckeInvolutionFromSplitR30.input_of_split_crossed
feit_assert_no_direct_conclusion_hypothesis Feit.StableHeckeInvolutionInputR29.scalarDiagram_tmul
feit_assert_no_direct_conclusion_hypothesis Feit.StableHeckeScalarTransportR29.split_transfer
feit_assert_no_direct_conclusion_hypothesis Feit.StableHeckeScalarTransportR29.tensor_diagram_transfer
feit_assert_no_direct_conclusion_hypothesis Feit.StableHeckeScalarTransportR29.scalarDiagram_transfer
feit_assert_no_direct_conclusion_hypothesis Feit.StableHeckeScalarTransportR29.mapProduct_single
feit_assert_no_direct_conclusion_hypothesis Feit.StableHeckeScalarTransportR29.mapUnit_square
feit_assert_no_direct_conclusion_hypothesis Feit.StableHeckeScalarTransportR29.inner_on_mapped_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.StableHeckeScalarTransportR29.inner_all_matrices
run_cmd do
  let declaration := `Feit.F4WholeCrossedHeckeInputR30.Input
  unless declaration.toString == "Feit.F4WholeCrossedHeckeInputR30.Input" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4WholeCrossedHeckeInputR30.Input"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4WholeCrossedHeckeInputR30.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4WholeCrossedHeckeInputR30.Input"
feit_assert_only_standard_axioms Feit.ExceptionalFlagHeckeActionR29.intertwines_of_generators
feit_assert_only_standard_axioms Feit.ExceptionalFlagHeckeActionR29.normal_commutes
feit_assert_only_standard_axioms Feit.ExceptionalFlagHeckeActionR29.exceptional_intertwines
feit_assert_only_standard_axioms Feit.ExceptionalFlagHeckeActionR29.diagram_involutive
feit_assert_only_standard_axioms Feit.ExceptionalFlagHeckeActionR29.exceptional_square_commutes
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.gamma_period
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.gamma_covariance
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.coefficient_normal
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.coefficient_gamma
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.diagram_involution
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.rational_intertwining
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.complex_rational_intertwining
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.coefficient_rational_action
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.full_tmul
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.full_intertwining
feit_assert_only_standard_axioms Feit.F4OriginalRationalPrimitiveR30.rationalPrimitive_idempotent
feit_assert_only_standard_axioms Feit.F4OriginalRationalPrimitiveR30.exists_original_rational_primitive
feit_assert_only_standard_axioms Feit.F4OriginalRationalPrimitiveR30.exists_original_rational_square_extension
feit_assert_only_standard_axioms Feit.F4OriginalRationalSquareExtensionR30.square_commutant
feit_assert_only_standard_axioms Feit.F4OriginalRationalSquareExtensionR30.rational_square_covariance
feit_assert_only_standard_axioms Feit.F4OriginalRationalSquareExtensionR30.rational_square_period
feit_assert_only_standard_axioms Feit.F4OriginalRationalSquareExtensionR30.extension_inl
feit_assert_only_standard_axioms Feit.F4OriginalRationalSquareExtensionR30.extension_generator
feit_assert_only_standard_axioms Feit.F4OriginalRationalSquareExtensionR30.extension_irreducible
feit_assert_only_standard_axioms Feit.F4OriginalSquareActionR30.tensorDiagram_involution
feit_assert_only_standard_axioms Feit.F4OriginalSquareActionR30.square_rational_commutes
feit_assert_only_standard_axioms Feit.F4OriginalSquareActionR30.square_full_commutes
feit_assert_only_standard_axioms Feit.F4OriginalSquareActionR30.square_endomorphism_commutes
feit_assert_only_standard_axioms Feit.F4OriginalSquareActionR30.principal_square_fixed
feit_assert_only_standard_axioms Feit.F4OriginalSquareActionR30.nonstable_inertia_image
feit_assert_only_standard_axioms Feit.F4OriginalStableBlockR29.split_blockElement
feit_assert_only_standard_axioms Feit.F4OriginalStableBlockR29.split_rational_injective
feit_assert_only_standard_axioms Feit.F4OriginalStableBlockR29.block_original
feit_assert_only_standard_axioms Feit.F4OriginalStableBlockR29.stable_factor_of_commutes
feit_assert_only_standard_axioms Feit.F4OriginalStableBlockR29.exists_original_involution
feit_assert_only_standard_axioms Feit.F4QuadraticMatrixTransportR29.complexUnit_val
feit_assert_only_standard_axioms Feit.F4QuadraticMatrixTransportR29.complexUnit_entry
feit_assert_only_standard_axioms Feit.F4QuadraticMatrixTransportR29.complexUnit_square
feit_assert_only_standard_axioms Feit.F4QuadraticMatrixTransportR29.complexUnit_entry_mem
feit_assert_only_standard_axioms Feit.F4QuadraticMatrixTransportR29.complexUnit_entry_fixed
feit_assert_only_standard_axioms Feit.MatrixProductStableBlockR30.single_one_mul
feit_assert_only_standard_axioms Feit.MatrixProductStableBlockR30.single_mul
feit_assert_only_standard_axioms Feit.MatrixProductStableBlockR30.single_add
feit_assert_only_standard_axioms Feit.MatrixProductStableBlockR30.single_smul
feit_assert_only_standard_axioms Feit.MatrixProductStableBlockR30.image_single
feit_assert_only_standard_axioms Feit.MatrixProductStableBlockR30.inverse_fixed
feit_assert_only_standard_axioms Feit.MatrixProductStableBlockR30.blockAutomorphism_single
feit_assert_only_standard_axioms Feit.SplitCrossedMatrixNormalizationR30.exists_normalized_of_inner
feit_assert_only_standard_axioms Feit.SplitCrossedStableBlockR30.exists_normalized_block
feit_assert_only_standard_axioms Feit.StableHeckeInvolutionFromSplitR30.input_of_split_crossed
feit_assert_only_standard_axioms Feit.StableHeckeInvolutionInputR29.scalarDiagram_tmul
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.split_transfer
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.tensor_diagram_transfer
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.scalarDiagram_transfer
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.mapProduct_single
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.mapUnit_square
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.inner_on_mapped_matrix
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.inner_all_matrices
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.gamma
feit_assert_only_standard_axioms Feit.F4OriginalFlagOperatorsR29.tensorDiagram
feit_assert_only_standard_axioms Feit.F4OriginalRationalPrimitiveR30.rationalPrimitive
feit_assert_only_standard_axioms Feit.F4OriginalRationalPrimitiveR30.primitiveBaseChangeEquiv
feit_assert_only_standard_axioms Feit.F4OriginalRationalSquareExtensionR30.extension
feit_assert_only_standard_axioms Feit.F4OriginalStableBlockR29.blockElement
feit_assert_only_standard_axioms Feit.F4QuadraticMatrixTransportR29.quadraticField
feit_assert_only_standard_axioms Feit.F4QuadraticMatrixTransportR29.complexUnit
feit_assert_only_standard_axioms Feit.F4QuadraticPrimitiveR30.quadraticPrimitive
feit_assert_only_standard_axioms Feit.F4QuadraticPrimitiveR30.fromRational
feit_assert_only_standard_axioms Feit.F4QuadraticPrimitiveR30.toComplex
feit_assert_only_standard_axioms Feit.F4WholeCrossedHeckeInputR30.Input
feit_assert_only_standard_axioms Feit.MatrixProductStableBlockR30.blockAutomorphism
feit_assert_only_standard_axioms Feit.StableHeckeInvolutionInputR29.scalarDiagram
feit_assert_only_standard_axioms Feit.StableHeckeInvolutionInputR29.Input
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.mapProduct
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.tensorTransfer
feit_assert_only_standard_axioms Feit.StableHeckeScalarTransportR29.mapUnit
feit_assert_module_axioms Feit.ExceptionalFlagHeckeActionR29
feit_assert_module_axioms Feit.F4OriginalFlagOperatorsR29
feit_assert_module_axioms Feit.F4OriginalRationalPrimitiveR30
feit_assert_module_axioms Feit.F4OriginalRationalSquareExtensionR30
feit_assert_module_axioms Feit.F4OriginalSquareActionR30
feit_assert_module_axioms Feit.F4OriginalStableBlockR29
feit_assert_module_axioms Feit.F4QuadraticMatrixTransportR29
feit_assert_module_axioms Feit.F4QuadraticPrimitiveR30
feit_assert_module_axioms Feit.F4WholeCrossedHeckeInputR30
feit_assert_module_axioms Feit.MatrixProductStableBlockR30
feit_assert_module_axioms Feit.SplitCrossedMatrixNormalizationR30
feit_assert_module_axioms Feit.SplitCrossedStableBlockR30
feit_assert_module_axioms Feit.StableHeckeInvolutionFromSplitR30
feit_assert_module_axioms Feit.StableHeckeInvolutionInputR29
feit_assert_module_axioms Feit.StableHeckeScalarTransportR29
