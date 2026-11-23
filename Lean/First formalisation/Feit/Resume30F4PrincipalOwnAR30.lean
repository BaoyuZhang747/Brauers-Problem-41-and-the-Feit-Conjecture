import Feit.AxiomGate
import Feit.CyclicSquareLowerLineR30
import Feit.F4FieldFlagOperatorsR30
import Feit.F4FixedCyclicLowerR29
import Feit.F4FixedUpperMatchedR30
import Feit.F4OriginalCharacterInertiaR30
import Feit.F4OriginalConstituentBlockR30
import Feit.F4OriginalFixedEightR30
import Feit.F4OriginalLowerGeometryR30
import Feit.F4OriginalNonstableUpperR30
import Feit.F4OriginalPrincipalInterfacesR29
import Feit.F4OriginalQuadraticExtensionR30
import Feit.F4RationalFullActionR30
import Feit.F4SqrtTwoCyclotomicFieldR29
import Feit.F4StableHeckeInvolutionR30
import Feit.MatrixAutomorphismInnerR30

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.geometry
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.line_coefficient_fixed
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.line_coefficient_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.line_generator
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.line_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.line_generator_one
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.line_generator_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.line_normal_field
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.line_normal_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.line_normal_value
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.line_normal_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.normal_le
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.normal_le" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.normal_surjective
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.normal_surjective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FieldFlagOperatorsR30.fieldGamma_period
  unless declaration.toString == "Feit.F4FieldFlagOperatorsR30.fieldGamma_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FieldFlagOperatorsR30.fieldGamma_covariance
  unless declaration.toString == "Feit.F4FieldFlagOperatorsR30.fieldGamma_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FieldFlagOperatorsR30.full_tmul
  unless declaration.toString == "Feit.F4FieldFlagOperatorsR30.full_tmul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FieldFlagOperatorsR30.field_full_intertwining
  unless declaration.toString == "Feit.F4FieldFlagOperatorsR30.field_full_intertwining" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.trivialLang
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.trivialLang" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.element_eq_outer
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.element_eq_outer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.lowerEquiv_original
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.lowerEquiv_original" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.faithful_field
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.faithful_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.beta_field
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.beta_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.same_carrier_line
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.same_carrier_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.same_line_fixed
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.same_line_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.exists_fixed_line
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.exists_fixed_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedUpperMatchedR30.upper_value
  unless declaration.toString == "Feit.F4FixedUpperMatchedR30.upper_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedUpperMatchedR30.upper_normal
  unless declaration.toString == "Feit.F4FixedUpperMatchedR30.upper_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedUpperMatchedR30.upper_fixed
  unless declaration.toString == "Feit.F4FixedUpperMatchedR30.upper_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedUpperMatchedR30.exists_realization
  unless declaration.toString == "Feit.F4FixedUpperMatchedR30.exists_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCharacterInertiaR30.character_value_outer
  unless declaration.toString == "Feit.F4OriginalCharacterInertiaR30.character_value_outer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCharacterInertiaR30.stable_stabilizer
  unless declaration.toString == "Feit.F4OriginalCharacterInertiaR30.stable_stabilizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCharacterInertiaR30.stable_action_image
  unless declaration.toString == "Feit.F4OriginalCharacterInertiaR30.stable_action_image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCharacterInertiaR30.nonstable_fixed_iff_square
  unless declaration.toString == "Feit.F4OriginalCharacterInertiaR30.nonstable_fixed_iff_square" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCharacterInertiaR30.nonstable_stabilizer
  unless declaration.toString == "Feit.F4OriginalCharacterInertiaR30.nonstable_stabilizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalCharacterInertiaR30.nonstable_action_image
  unless declaration.toString == "Feit.F4OriginalCharacterInertiaR30.nonstable_action_image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalConstituentBlockR30.exists_unique_block
  unless declaration.toString == "Feit.F4OriginalConstituentBlockR30.exists_unique_block" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFixedEightR30.lower_card
  unless declaration.toString == "Feit.F4OriginalFixedEightR30.lower_card" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFixedEightR30.lower_fixed
  unless declaration.toString == "Feit.F4OriginalFixedEightR30.lower_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFixedEightR30.same_original_line
  unless declaration.toString == "Feit.F4OriginalFixedEightR30.same_original_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalLowerGeometryR30.alpha_field
  unless declaration.toString == "Feit.F4OriginalLowerGeometryR30.alpha_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalLowerGeometryR30.cover
  unless declaration.toString == "Feit.F4OriginalLowerGeometryR30.cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalLowerGeometryR30.intersection
  unless declaration.toString == "Feit.F4OriginalLowerGeometryR30.intersection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalLowerGeometryR30.lower_lt_normal
  unless declaration.toString == "Feit.F4OriginalLowerGeometryR30.lower_lt_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalLowerGeometryR30.lower_trace
  unless declaration.toString == "Feit.F4OriginalLowerGeometryR30.lower_trace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalNonstableUpperR30.exists_nonstable_upper
  unless declaration.toString == "Feit.F4OriginalNonstableUpperR30.exists_nonstable_upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalQuadraticExtensionR30.quadratic_inner
  unless declaration.toString == "Feit.F4OriginalQuadraticExtensionR30.quadratic_inner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalQuadraticExtensionR30.exists_original_quadratic_extension
  unless declaration.toString == "Feit.F4OriginalQuadraticExtensionR30.exists_original_quadratic_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalFullActionR30.full_one_tmul
  unless declaration.toString == "Feit.F4RationalFullActionR30.full_one_tmul" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalFullActionR30.full_complex_eq
  unless declaration.toString == "Feit.F4RationalFullActionR30.full_complex_eq" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4SqrtTwoCyclotomicFieldR29.sqrt_two_mem
  unless declaration.toString == "Feit.F4SqrtTwoCyclotomicFieldR29.sqrt_two_mem" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4SqrtTwoCyclotomicFieldR29.adjoin_sqrt_two_le
  unless declaration.toString == "Feit.F4SqrtTwoCyclotomicFieldR29.adjoin_sqrt_two_le" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4StableHeckeInvolutionR30.stable_involution_of_whole
  unless declaration.toString == "Feit.F4StableHeckeInvolutionR30.stable_involution_of_whole" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.MatrixAutomorphismInnerR30.exists_inner
  unless declaration.toString == "Feit.MatrixAutomorphismInnerR30.exists_inner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.intersectionEquiv
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.intersectionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.line
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.lower
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicSquareLowerLineR30.squareGenerator
  unless declaration.toString == "Feit.CyclicSquareLowerLineR30.squareGenerator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FieldFlagOperatorsR30.fieldGamma
  unless declaration.toString == "Feit.F4FieldFlagOperatorsR30.fieldGamma" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FieldFlagOperatorsR30.fieldDiagram
  unless declaration.toString == "Feit.F4FieldFlagOperatorsR30.fieldDiagram" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.lower
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.element
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.element" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.lowerEquiv
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.lowerEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedCyclicLowerR29.beta
  unless declaration.toString == "Feit.F4FixedCyclicLowerR29.beta" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4FixedUpperMatchedR30.upper
  unless declaration.toString == "Feit.F4FixedUpperMatchedR30.upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFixedEightR30.lower
  unless declaration.toString == "Feit.F4OriginalFixedEightR30.lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalFixedEightR30.lowerFinite
  unless declaration.toString == "Feit.F4OriginalFixedEightR30.lowerFinite" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalLowerGeometryR30.alpha
  unless declaration.toString == "Feit.F4OriginalLowerGeometryR30.alpha" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalLowerGeometryR30.geometry
  unless declaration.toString == "Feit.F4OriginalLowerGeometryR30.geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalLowerGeometryR30.intersectionEquiv
  unless declaration.toString == "Feit.F4OriginalLowerGeometryR30.intersectionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.Hecke
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.Hecke" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.quadraticField
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.quadraticField" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.FlagGeometry
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.FlagGeometry" do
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
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.Flag
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.Flag" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.normal
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.exceptionalUnit
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.exceptionalUnit" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.complexFlag
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.complexFlag" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.Principal
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.Principal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.HeckeData
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.HeckeData" do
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
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.StableInvolutionInput
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.StableInvolutionInput" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.FixedEightInput
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.FixedEightInput" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalFullActionR30.full
  unless declaration.toString == "Feit.F4RationalFullActionR30.full" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.CyclicSquareLowerLineR30, `Feit.F4FieldFlagOperatorsR30, `Feit.F4FixedCyclicLowerR29, `Feit.F4FixedUpperMatchedR30, `Feit.F4OriginalCharacterInertiaR30, `Feit.F4OriginalConstituentBlockR30, `Feit.F4OriginalFixedEightR30, `Feit.F4OriginalLowerGeometryR30, `Feit.F4OriginalNonstableUpperR30, `Feit.F4OriginalPrincipalInterfacesR29, `Feit.F4OriginalQuadraticExtensionR30, `Feit.F4RationalFullActionR30, `Feit.F4SqrtTwoCyclotomicFieldR29, `Feit.F4StableHeckeInvolutionR30, `Feit.MatrixAutomorphismInnerR30] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicSquareLowerLineR30.geometry
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicSquareLowerLineR30.line_coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicSquareLowerLineR30.line_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicSquareLowerLineR30.line_generator_one
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicSquareLowerLineR30.line_normal_field
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicSquareLowerLineR30.line_normal_value
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicSquareLowerLineR30.normal_le
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicSquareLowerLineR30.normal_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.F4FieldFlagOperatorsR30.fieldGamma_period
feit_assert_no_direct_conclusion_hypothesis Feit.F4FieldFlagOperatorsR30.fieldGamma_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.F4FieldFlagOperatorsR30.full_tmul
feit_assert_no_direct_conclusion_hypothesis Feit.F4FieldFlagOperatorsR30.field_full_intertwining
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedCyclicLowerR29.trivialLang
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedCyclicLowerR29.element_eq_outer
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedCyclicLowerR29.lowerEquiv_original
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedCyclicLowerR29.faithful_field
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedCyclicLowerR29.beta_field
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedCyclicLowerR29.same_carrier_line
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedCyclicLowerR29.same_line_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedCyclicLowerR29.exists_fixed_line
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedUpperMatchedR30.upper_value
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedUpperMatchedR30.upper_normal
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedUpperMatchedR30.upper_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.F4FixedUpperMatchedR30.exists_realization
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCharacterInertiaR30.character_value_outer
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCharacterInertiaR30.stable_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCharacterInertiaR30.stable_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCharacterInertiaR30.nonstable_fixed_iff_square
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCharacterInertiaR30.nonstable_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCharacterInertiaR30.nonstable_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalConstituentBlockR30.exists_unique_block
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFixedEightR30.lower_card
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFixedEightR30.lower_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalFixedEightR30.same_original_line
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalLowerGeometryR30.alpha_field
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalLowerGeometryR30.cover
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalLowerGeometryR30.intersection
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalLowerGeometryR30.lower_lt_normal
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalLowerGeometryR30.lower_trace
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalNonstableUpperR30.exists_nonstable_upper
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalQuadraticExtensionR30.quadratic_inner
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalQuadraticExtensionR30.exists_original_quadratic_extension
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalFullActionR30.full_one_tmul
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalFullActionR30.full_complex_eq
feit_assert_no_direct_conclusion_hypothesis Feit.F4SqrtTwoCyclotomicFieldR29.sqrt_two_mem
feit_assert_no_direct_conclusion_hypothesis Feit.F4SqrtTwoCyclotomicFieldR29.adjoin_sqrt_two_le
feit_assert_no_direct_conclusion_hypothesis Feit.F4StableHeckeInvolutionR30.stable_involution_of_whole
feit_assert_no_direct_conclusion_hypothesis Feit.MatrixAutomorphismInnerR30.exists_inner
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.FlagGeometry
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.FlagGeometry" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.HeckeData
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.HeckeData" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.FixedEightInput
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.FixedEightInput" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.Principal
  unless declaration.toString == "Feit.F4OriginalPrincipalInterfacesR29.Principal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4OriginalPrincipalInterfacesR29.FlagGeometry"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4OriginalPrincipalInterfacesR29.FlagGeometry
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4OriginalPrincipalInterfacesR29.FlagGeometry"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4OriginalPrincipalInterfacesR29.HeckeData"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4OriginalPrincipalInterfacesR29.HeckeData
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4OriginalPrincipalInterfacesR29.HeckeData"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4OriginalPrincipalInterfacesR29.FixedEightInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4OriginalPrincipalInterfacesR29.FixedEightInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4OriginalPrincipalInterfacesR29.FixedEightInput"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4OriginalPrincipalInterfacesR29.Principal"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4OriginalPrincipalInterfacesR29.Principal
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4OriginalPrincipalInterfacesR29.Principal"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.FlagGeometry.mk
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
  let declaration := `Feit.F4OriginalPrincipalInterfacesR29.HeckeData.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.geometry
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.line_coefficient_fixed
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.line_generator
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.line_generator_one
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.line_normal_field
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.line_normal_value
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.normal_le
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.normal_surjective
feit_assert_only_standard_axioms Feit.F4FieldFlagOperatorsR30.fieldGamma_period
feit_assert_only_standard_axioms Feit.F4FieldFlagOperatorsR30.fieldGamma_covariance
feit_assert_only_standard_axioms Feit.F4FieldFlagOperatorsR30.full_tmul
feit_assert_only_standard_axioms Feit.F4FieldFlagOperatorsR30.field_full_intertwining
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.trivialLang
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.element_eq_outer
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.lowerEquiv_original
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.faithful_field
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.beta_field
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.same_carrier_line
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.same_line_fixed
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.exists_fixed_line
feit_assert_only_standard_axioms Feit.F4FixedUpperMatchedR30.upper_value
feit_assert_only_standard_axioms Feit.F4FixedUpperMatchedR30.upper_normal
feit_assert_only_standard_axioms Feit.F4FixedUpperMatchedR30.upper_fixed
feit_assert_only_standard_axioms Feit.F4FixedUpperMatchedR30.exists_realization
feit_assert_only_standard_axioms Feit.F4OriginalCharacterInertiaR30.character_value_outer
feit_assert_only_standard_axioms Feit.F4OriginalCharacterInertiaR30.stable_stabilizer
feit_assert_only_standard_axioms Feit.F4OriginalCharacterInertiaR30.stable_action_image
feit_assert_only_standard_axioms Feit.F4OriginalCharacterInertiaR30.nonstable_fixed_iff_square
feit_assert_only_standard_axioms Feit.F4OriginalCharacterInertiaR30.nonstable_stabilizer
feit_assert_only_standard_axioms Feit.F4OriginalCharacterInertiaR30.nonstable_action_image
feit_assert_only_standard_axioms Feit.F4OriginalConstituentBlockR30.exists_unique_block
feit_assert_only_standard_axioms Feit.F4OriginalFixedEightR30.lower_card
feit_assert_only_standard_axioms Feit.F4OriginalFixedEightR30.lower_fixed
feit_assert_only_standard_axioms Feit.F4OriginalFixedEightR30.same_original_line
feit_assert_only_standard_axioms Feit.F4OriginalLowerGeometryR30.alpha_field
feit_assert_only_standard_axioms Feit.F4OriginalLowerGeometryR30.cover
feit_assert_only_standard_axioms Feit.F4OriginalLowerGeometryR30.intersection
feit_assert_only_standard_axioms Feit.F4OriginalLowerGeometryR30.lower_lt_normal
feit_assert_only_standard_axioms Feit.F4OriginalLowerGeometryR30.lower_trace
feit_assert_only_standard_axioms Feit.F4OriginalNonstableUpperR30.exists_nonstable_upper
feit_assert_only_standard_axioms Feit.F4OriginalQuadraticExtensionR30.quadratic_inner
feit_assert_only_standard_axioms Feit.F4OriginalQuadraticExtensionR30.exists_original_quadratic_extension
feit_assert_only_standard_axioms Feit.F4RationalFullActionR30.full_one_tmul
feit_assert_only_standard_axioms Feit.F4RationalFullActionR30.full_complex_eq
feit_assert_only_standard_axioms Feit.F4SqrtTwoCyclotomicFieldR29.sqrt_two_mem
feit_assert_only_standard_axioms Feit.F4SqrtTwoCyclotomicFieldR29.adjoin_sqrt_two_le
feit_assert_only_standard_axioms Feit.F4StableHeckeInvolutionR30.stable_involution_of_whole
feit_assert_only_standard_axioms Feit.MatrixAutomorphismInnerR30.exists_inner
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.intersectionEquiv
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.line
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.lower
feit_assert_only_standard_axioms Feit.CyclicSquareLowerLineR30.squareGenerator
feit_assert_only_standard_axioms Feit.F4FieldFlagOperatorsR30.fieldGamma
feit_assert_only_standard_axioms Feit.F4FieldFlagOperatorsR30.fieldDiagram
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.lower
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.element
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.lowerEquiv
feit_assert_only_standard_axioms Feit.F4FixedCyclicLowerR29.beta
feit_assert_only_standard_axioms Feit.F4FixedUpperMatchedR30.upper
feit_assert_only_standard_axioms Feit.F4OriginalFixedEightR30.lower
feit_assert_only_standard_axioms Feit.F4OriginalFixedEightR30.lowerFinite
feit_assert_only_standard_axioms Feit.F4OriginalLowerGeometryR30.alpha
feit_assert_only_standard_axioms Feit.F4OriginalLowerGeometryR30.geometry
feit_assert_only_standard_axioms Feit.F4OriginalLowerGeometryR30.intersectionEquiv
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.Hecke
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.quadraticField
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.FlagGeometry
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.Flag
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.normal
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.exceptionalUnit
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.complexFlag
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.Principal
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.HeckeData
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.StableInvolutionInput
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalInterfacesR29.FixedEightInput
feit_assert_only_standard_axioms Feit.F4RationalFullActionR30.full
feit_assert_module_axioms Feit.CyclicSquareLowerLineR30
feit_assert_module_axioms Feit.F4FieldFlagOperatorsR30
feit_assert_module_axioms Feit.F4FixedCyclicLowerR29
feit_assert_module_axioms Feit.F4FixedUpperMatchedR30
feit_assert_module_axioms Feit.F4OriginalCharacterInertiaR30
feit_assert_module_axioms Feit.F4OriginalConstituentBlockR30
feit_assert_module_axioms Feit.F4OriginalFixedEightR30
feit_assert_module_axioms Feit.F4OriginalLowerGeometryR30
feit_assert_module_axioms Feit.F4OriginalNonstableUpperR30
feit_assert_module_axioms Feit.F4OriginalPrincipalInterfacesR29
feit_assert_module_axioms Feit.F4OriginalQuadraticExtensionR30
feit_assert_module_axioms Feit.F4RationalFullActionR30
feit_assert_module_axioms Feit.F4SqrtTwoCyclotomicFieldR29
feit_assert_module_axioms Feit.F4StableHeckeInvolutionR30
feit_assert_module_axioms Feit.MatrixAutomorphismInnerR30
