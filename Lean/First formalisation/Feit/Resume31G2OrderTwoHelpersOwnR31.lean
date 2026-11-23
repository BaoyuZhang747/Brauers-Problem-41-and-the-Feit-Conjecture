import Feit.AxiomGate
import Feit.FullEndOppositeMultiplicityOneR30
import Feit.FullEndSelectedRationalExtensionR31
import Feit.G2OrderTwoJordanRationalityR30
import Feit.G2QuadraticBorelFullOuterR30
import Feit.G2QuadraticTorusFixedCharacterR30
import Feit.RationalMultiplicityOneExtensionR30

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.FullEndOppositeMultiplicityOneR30.precomposition_apply
  unless declaration.toString == "Feit.FullEndOppositeMultiplicityOneR30.precomposition_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndOppositeMultiplicityOneR30.hom_finrank_one
  unless declaration.toString == "Feit.FullEndOppositeMultiplicityOneR30.hom_finrank_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndOppositeMultiplicityOneR30.multiplicity_one
  unless declaration.toString == "Feit.FullEndOppositeMultiplicityOneR30.multiplicity_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndSelectedRationalExtensionR31.hom_finite
  unless declaration.toString == "Feit.FullEndSelectedRationalExtensionR31.hom_finite" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndSelectedRationalExtensionR31.multiplicity_one
  unless declaration.toString == "Feit.FullEndSelectedRationalExtensionR31.multiplicity_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndSelectedRationalExtensionR31.exists_rational_extension
  unless declaration.toString == "Feit.FullEndSelectedRationalExtensionR31.exists_rational_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndSelectedRationalExtensionR31.realization
  unless declaration.toString == "Feit.FullEndSelectedRationalExtensionR31.realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OrderTwoJordanRationalityR30.coefficient_label_fixed
  unless declaration.toString == "Feit.G2OrderTwoJordanRationalityR30.coefficient_label_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OrderTwoJordanRationalityR30.inner_label_fixed
  unless declaration.toString == "Feit.G2OrderTwoJordanRationalityR30.inner_label_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OrderTwoJordanRationalityR30.field_le_bot
  unless declaration.toString == "Feit.G2OrderTwoJordanRationalityR30.field_le_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OrderTwoJordanRationalityR30.character_rational
  unless declaration.toString == "Feit.G2OrderTwoJordanRationalityR30.character_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticBorelFullOuterR30.full_outer_invariant
  unless declaration.toString == "Feit.G2QuadraticBorelFullOuterR30.full_outer_invariant" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticBorelFullOuterR30.extension_normal
  unless declaration.toString == "Feit.G2QuadraticBorelFullOuterR30.extension_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticBorelFullOuterR30.extension_outer
  unless declaration.toString == "Feit.G2QuadraticBorelFullOuterR30.extension_outer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticBorelFullOuterR30.inclusion_injective
  unless declaration.toString == "Feit.G2QuadraticBorelFullOuterR30.inclusion_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticBorelFullOuterR30.inclusion_range
  unless declaration.toString == "Feit.G2QuadraticBorelFullOuterR30.inclusion_range" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticBorelFullOuterR30.extension_rational
  unless declaration.toString == "Feit.G2QuadraticBorelFullOuterR30.extension_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2QuadraticTorusFixedCharacterR30 `Feit.G2QuadraticTorusFixedCharacterR30.quadratic_pow_odd
  unless declaration.toString == "_private.Feit.G2QuadraticTorusFixedCharacterR30.0.Feit.G2QuadraticTorusFixedCharacterR30.quadratic_pow_odd" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticTorusFixedCharacterR30.quadratic_values_rational
  unless declaration.toString == "Feit.G2QuadraticTorusFixedCharacterR30.quadratic_values_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticTorusFixedCharacterR30.exceptional_exists_fixed
  unless declaration.toString == "Feit.G2QuadraticTorusFixedCharacterR30.exceptional_exists_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticTorusFixedCharacterR30.ordinary_fixed
  unless declaration.toString == "Feit.G2QuadraticTorusFixedCharacterR30.ordinary_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.RationalMultiplicityOneExtensionR30.selected_rational
  unless declaration.toString == "Feit.RationalMultiplicityOneExtensionR30.selected_rational" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndOppositeMultiplicityOneR30.precompositionModule
  unless declaration.toString == "Feit.FullEndOppositeMultiplicityOneR30.precompositionModule" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndOppositeMultiplicityOneR30.precompositionInstance
  unless declaration.toString == "Feit.FullEndOppositeMultiplicityOneR30.precompositionInstance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndOppositeMultiplicityOneR30.precompositionScalarTower
  unless declaration.toString == "Feit.FullEndOppositeMultiplicityOneR30.precompositionScalarTower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndSelectedRationalExtensionR31.normalModule
  unless declaration.toString == "Feit.FullEndSelectedRationalExtensionR31.normalModule" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndSelectedRationalExtensionR31.characterModule
  unless declaration.toString == "Feit.FullEndSelectedRationalExtensionR31.characterModule" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndSelectedRationalExtensionR31.homSpace
  unless declaration.toString == "Feit.FullEndSelectedRationalExtensionR31.homSpace" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FullEndSelectedRationalExtensionR31.precomposition
  unless declaration.toString == "Feit.FullEndSelectedRationalExtensionR31.precomposition" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OrderTwoJordanRationalityR30.Source
  unless declaration.toString == "Feit.G2OrderTwoJordanRationalityR30.Source" do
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
  let declaration := `Feit.G2QuadraticBorelFullOuterR30.lineStabilizer
  unless declaration.toString == "Feit.G2QuadraticBorelFullOuterR30.lineStabilizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticBorelFullOuterR30.extension
  unless declaration.toString == "Feit.G2QuadraticBorelFullOuterR30.extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2QuadraticBorelFullOuterR30.inclusion
  unless declaration.toString == "Feit.G2QuadraticBorelFullOuterR30.inclusion" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.FullEndOppositeMultiplicityOneR30, `Feit.FullEndSelectedRationalExtensionR31, `Feit.G2OrderTwoJordanRationalityR30, `Feit.G2QuadraticBorelFullOuterR30, `Feit.G2QuadraticTorusFixedCharacterR30, `Feit.RationalMultiplicityOneExtensionR30] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.FullEndOppositeMultiplicityOneR30.precomposition_apply
feit_assert_no_direct_conclusion_hypothesis Feit.FullEndOppositeMultiplicityOneR30.hom_finrank_one
feit_assert_no_direct_conclusion_hypothesis Feit.FullEndOppositeMultiplicityOneR30.multiplicity_one
feit_assert_no_direct_conclusion_hypothesis Feit.FullEndSelectedRationalExtensionR31.hom_finite
feit_assert_no_direct_conclusion_hypothesis Feit.FullEndSelectedRationalExtensionR31.multiplicity_one
feit_assert_no_direct_conclusion_hypothesis Feit.FullEndSelectedRationalExtensionR31.exists_rational_extension
feit_assert_no_direct_conclusion_hypothesis Feit.FullEndSelectedRationalExtensionR31.realization
feit_assert_no_direct_conclusion_hypothesis Feit.G2OrderTwoJordanRationalityR30.coefficient_label_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OrderTwoJordanRationalityR30.inner_label_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OrderTwoJordanRationalityR30.field_le_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2OrderTwoJordanRationalityR30.character_rational
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelFullOuterR30.full_outer_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelFullOuterR30.extension_normal
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelFullOuterR30.extension_outer
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelFullOuterR30.inclusion_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelFullOuterR30.inclusion_range
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelFullOuterR30.extension_rational
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2QuadraticTorusFixedCharacterR30 `Feit.G2QuadraticTorusFixedCharacterR30.quadratic_pow_odd
  unless declaration.toString == "_private.Feit.G2QuadraticTorusFixedCharacterR30.0.Feit.G2QuadraticTorusFixedCharacterR30.quadratic_pow_odd" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticTorusFixedCharacterR30.quadratic_values_rational
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticTorusFixedCharacterR30.exceptional_exists_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticTorusFixedCharacterR30.ordinary_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.RationalMultiplicityOneExtensionR30.selected_rational
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OrderTwoJordanRationalityR30.Source"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2OrderTwoJordanRationalityR30.Source
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OrderTwoJordanRationalityR30.Source"
run_cmd do
  let declaration := `Feit.G2OrderTwoJordanRationalityR30.Source.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.FullEndOppositeMultiplicityOneR30.precomposition_apply
feit_assert_only_standard_axioms Feit.FullEndOppositeMultiplicityOneR30.hom_finrank_one
feit_assert_only_standard_axioms Feit.FullEndOppositeMultiplicityOneR30.multiplicity_one
feit_assert_only_standard_axioms Feit.FullEndSelectedRationalExtensionR31.hom_finite
feit_assert_only_standard_axioms Feit.FullEndSelectedRationalExtensionR31.multiplicity_one
feit_assert_only_standard_axioms Feit.FullEndSelectedRationalExtensionR31.exists_rational_extension
feit_assert_only_standard_axioms Feit.FullEndSelectedRationalExtensionR31.realization
feit_assert_only_standard_axioms Feit.G2OrderTwoJordanRationalityR30.coefficient_label_fixed
feit_assert_only_standard_axioms Feit.G2OrderTwoJordanRationalityR30.inner_label_fixed
feit_assert_only_standard_axioms Feit.G2OrderTwoJordanRationalityR30.field_le_bot
feit_assert_only_standard_axioms Feit.G2OrderTwoJordanRationalityR30.character_rational
feit_assert_only_standard_axioms Feit.G2QuadraticBorelFullOuterR30.full_outer_invariant
feit_assert_only_standard_axioms Feit.G2QuadraticBorelFullOuterR30.extension_normal
feit_assert_only_standard_axioms Feit.G2QuadraticBorelFullOuterR30.extension_outer
feit_assert_only_standard_axioms Feit.G2QuadraticBorelFullOuterR30.inclusion_injective
feit_assert_only_standard_axioms Feit.G2QuadraticBorelFullOuterR30.inclusion_range
feit_assert_only_standard_axioms Feit.G2QuadraticBorelFullOuterR30.extension_rational
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2QuadraticTorusFixedCharacterR30 `Feit.G2QuadraticTorusFixedCharacterR30.quadratic_pow_odd
  unless declaration.toString == "_private.Feit.G2QuadraticTorusFixedCharacterR30.0.Feit.G2QuadraticTorusFixedCharacterR30.quadratic_pow_odd" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2QuadraticTorusFixedCharacterR30.quadratic_values_rational
feit_assert_only_standard_axioms Feit.G2QuadraticTorusFixedCharacterR30.exceptional_exists_fixed
feit_assert_only_standard_axioms Feit.G2QuadraticTorusFixedCharacterR30.ordinary_fixed
feit_assert_only_standard_axioms Feit.RationalMultiplicityOneExtensionR30.selected_rational
feit_assert_only_standard_axioms Feit.FullEndOppositeMultiplicityOneR30.precompositionModule
feit_assert_only_standard_axioms Feit.FullEndOppositeMultiplicityOneR30.precompositionInstance
feit_assert_only_standard_axioms Feit.FullEndOppositeMultiplicityOneR30.precompositionScalarTower
feit_assert_only_standard_axioms Feit.FullEndSelectedRationalExtensionR31.normalModule
feit_assert_only_standard_axioms Feit.FullEndSelectedRationalExtensionR31.characterModule
feit_assert_only_standard_axioms Feit.FullEndSelectedRationalExtensionR31.homSpace
feit_assert_only_standard_axioms Feit.FullEndSelectedRationalExtensionR31.precomposition
feit_assert_only_standard_axioms Feit.G2OrderTwoJordanRationalityR30.Source
feit_assert_only_standard_axioms Feit.G2QuadraticBorelFullOuterR30.lineStabilizer
feit_assert_only_standard_axioms Feit.G2QuadraticBorelFullOuterR30.extension
feit_assert_only_standard_axioms Feit.G2QuadraticBorelFullOuterR30.inclusion
feit_assert_module_axioms Feit.FullEndOppositeMultiplicityOneR30
feit_assert_module_axioms Feit.FullEndSelectedRationalExtensionR31
feit_assert_module_axioms Feit.G2OrderTwoJordanRationalityR30
feit_assert_module_axioms Feit.G2QuadraticBorelFullOuterR30
feit_assert_module_axioms Feit.G2QuadraticTorusFixedCharacterR30
feit_assert_module_axioms Feit.RationalMultiplicityOneExtensionR30
