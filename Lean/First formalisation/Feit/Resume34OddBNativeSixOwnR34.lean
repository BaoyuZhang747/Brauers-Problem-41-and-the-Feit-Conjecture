import Feit.AxiomGate
import Feit.OddClassicalC4LowerR34
import Feit.OddClassicalDiagonalJoinR34
import Feit.OddOrthogonalNormCoordinatesR34
import Feit.OddOrthogonalThirdTorusR34
import Feit.OddOrthogonalSpinorTorusR34
import Feit.TorusGeneratedLineExtensionR19

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.OddClassicalC4LowerR34.negative_from_norm
  unless declaration.toString == "Feit.OddClassicalC4LowerR34.negative_from_norm" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddClassicalC4LowerR34.positive
  unless declaration.toString == "Feit.OddClassicalC4LowerR34.positive" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddClassicalDiagonalJoinR34.factors
  unless declaration.toString == "Feit.OddClassicalDiagonalJoinR34.factors" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddClassicalDiagonalJoinR34.intersection
  unless declaration.toString == "Feit.OddClassicalDiagonalJoinR34.intersection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddClassicalDiagonalJoinR34.supplement
  unless declaration.toString == "Feit.OddClassicalDiagonalJoinR34.supplement" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddClassicalDiagonalJoinR34.disjoint
  unless declaration.toString == "Feit.OddClassicalDiagonalJoinR34.disjoint" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddClassicalDiagonalJoinR34.hom_ext
  unless declaration.toString == "Feit.OddClassicalDiagonalJoinR34.hom_ext" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddClassicalDiagonalJoinR34.exists_extension
  unless declaration.toString == "Feit.OddClassicalDiagonalJoinR34.exists_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddClassicalDiagonalJoinR34.lower_field
  unless declaration.toString == "Feit.OddClassicalDiagonalJoinR34.lower_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddClassicalDiagonalJoinR34.coefficient_return
  unless declaration.toString == "Feit.OddClassicalDiagonalJoinR34.coefficient_return" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalNormCoordinatesR34.descend_rotation_coordinates
  unless declaration.toString == "Feit.OddOrthogonalNormCoordinatesR34.descend_rotation_coordinates" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalNormCoordinatesR34.original_lower
  unless declaration.toString == "Feit.OddOrthogonalNormCoordinatesR34.original_lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalThirdTorusR34.third_matrix
  unless declaration.toString == "Feit.OddOrthogonalThirdTorusR34.third_matrix" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalThirdTorusR34.third_injective
  unless declaration.toString == "Feit.OddOrthogonalThirdTorusR34.third_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalThirdTorusR34.third_det
  unless declaration.toString == "Feit.OddOrthogonalThirdTorusR34.third_det" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalThirdTorusR34.rotation_commutes_third
  unless declaration.toString == "Feit.OddOrthogonalThirdTorusR34.rotation_commutes_third" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalThirdTorusR34.quarter_coordinates
  unless declaration.toString == "Feit.OddOrthogonalThirdTorusR34.quarter_coordinates" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalThirdTorusR34.special_torus_disjoint
  unless declaration.toString == "Feit.OddOrthogonalThirdTorusR34.special_torus_disjoint" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalThirdTorusR34.third_map
  unless declaration.toString == "Feit.OddOrthogonalThirdTorusR34.third_map" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.theta_third
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.theta_third" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.special_le_kernel
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.special_le_kernel" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.spinor_surjective
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.spinor_surjective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.kernel_torus_cover
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.kernel_torus_cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.kernel_torus_intersection
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.kernel_torus_intersection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.special_torus_disjoint
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.special_torus_disjoint" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.torus_abelian
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.torus_abelian" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.torus_field_stable
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.torus_field_stable" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TorusGeneratedLineExtensionR19.exists_line
  unless declaration.toString == "Feit.TorusGeneratedLineExtensionR19.exists_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalNormCoordinatesR34.RotationCoordinates
  unless declaration.toString == "Feit.OddOrthogonalNormCoordinatesR34.RotationCoordinates" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalThirdTorusR34.third
  unless declaration.toString == "Feit.OddOrthogonalThirdTorusR34.third" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.SquareClasses
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.SquareClasses" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.torus
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.torus" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.OddClassicalC4LowerR34, `Feit.OddClassicalDiagonalJoinR34, `Feit.OddOrthogonalNormCoordinatesR34, `Feit.OddOrthogonalThirdTorusR34, `Feit.OddOrthogonalSpinorTorusR34, `Feit.TorusGeneratedLineExtensionR19] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalC4LowerR34.negative_from_norm
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalC4LowerR34.positive
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalDiagonalJoinR34.factors
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalDiagonalJoinR34.intersection
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalDiagonalJoinR34.supplement
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalDiagonalJoinR34.disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalDiagonalJoinR34.hom_ext
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalDiagonalJoinR34.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalDiagonalJoinR34.lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalDiagonalJoinR34.coefficient_return
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalNormCoordinatesR34.descend_rotation_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalNormCoordinatesR34.original_lower
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalThirdTorusR34.third_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalThirdTorusR34.third_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalThirdTorusR34.third_det
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalThirdTorusR34.rotation_commutes_third
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalThirdTorusR34.quarter_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalThirdTorusR34.special_torus_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalThirdTorusR34.third_map
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalSpinorTorusR34.theta_third
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalSpinorTorusR34.special_le_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalSpinorTorusR34.spinor_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalSpinorTorusR34.kernel_torus_cover
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalSpinorTorusR34.kernel_torus_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalSpinorTorusR34.special_torus_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalSpinorTorusR34.torus_abelian
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalSpinorTorusR34.torus_field_stable
feit_assert_no_direct_conclusion_hypothesis Feit.TorusGeneratedLineExtensionR19.exists_line
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.theta_third
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.theta_third" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.special_le_kernel
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.special_le_kernel" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.spinor_surjective
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.spinor_surjective" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.kernel_torus_cover
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.kernel_torus_cover" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.OddOrthogonalSpinorTorusR34.kernel_torus_intersection
  unless declaration.toString == "Feit.OddOrthogonalSpinorTorusR34.kernel_torus_intersection" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TorusGeneratedLineExtensionR19.exists_line
  unless declaration.toString == "Feit.TorusGeneratedLineExtensionR19.exists_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddOrthogonalNormCoordinatesR34.RotationCoordinates"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddOrthogonalNormCoordinatesR34.RotationCoordinates
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddOrthogonalNormCoordinatesR34.RotationCoordinates"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddOrthogonalThirdTorusR34.third"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddOrthogonalThirdTorusR34.third
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddOrthogonalThirdTorusR34.third"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddOrthogonalSpinorTorusR34.SquareClasses"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddOrthogonalSpinorTorusR34.SquareClasses
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddOrthogonalSpinorTorusR34.SquareClasses"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddOrthogonalSpinorTorusR34.torus"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddOrthogonalSpinorTorusR34.torus
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddOrthogonalSpinorTorusR34.torus"
feit_assert_only_standard_axioms Feit.OddClassicalC4LowerR34.negative_from_norm
feit_assert_only_standard_axioms Feit.OddClassicalC4LowerR34.positive
feit_assert_only_standard_axioms Feit.OddClassicalDiagonalJoinR34.factors
feit_assert_only_standard_axioms Feit.OddClassicalDiagonalJoinR34.intersection
feit_assert_only_standard_axioms Feit.OddClassicalDiagonalJoinR34.supplement
feit_assert_only_standard_axioms Feit.OddClassicalDiagonalJoinR34.disjoint
feit_assert_only_standard_axioms Feit.OddClassicalDiagonalJoinR34.hom_ext
feit_assert_only_standard_axioms Feit.OddClassicalDiagonalJoinR34.exists_extension
feit_assert_only_standard_axioms Feit.OddClassicalDiagonalJoinR34.lower_field
feit_assert_only_standard_axioms Feit.OddClassicalDiagonalJoinR34.coefficient_return
feit_assert_only_standard_axioms Feit.OddOrthogonalNormCoordinatesR34.descend_rotation_coordinates
feit_assert_only_standard_axioms Feit.OddOrthogonalNormCoordinatesR34.original_lower
feit_assert_only_standard_axioms Feit.OddOrthogonalThirdTorusR34.third_matrix
feit_assert_only_standard_axioms Feit.OddOrthogonalThirdTorusR34.third_injective
feit_assert_only_standard_axioms Feit.OddOrthogonalThirdTorusR34.third_det
feit_assert_only_standard_axioms Feit.OddOrthogonalThirdTorusR34.rotation_commutes_third
feit_assert_only_standard_axioms Feit.OddOrthogonalThirdTorusR34.quarter_coordinates
feit_assert_only_standard_axioms Feit.OddOrthogonalThirdTorusR34.special_torus_disjoint
feit_assert_only_standard_axioms Feit.OddOrthogonalThirdTorusR34.third_map
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.theta_third
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.special_le_kernel
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.spinor_surjective
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.kernel_torus_cover
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.kernel_torus_intersection
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.special_torus_disjoint
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.torus_abelian
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.torus_field_stable
feit_assert_only_standard_axioms Feit.TorusGeneratedLineExtensionR19.exists_line
feit_assert_only_standard_axioms Feit.OddOrthogonalNormCoordinatesR34.RotationCoordinates
feit_assert_only_standard_axioms Feit.OddOrthogonalThirdTorusR34.third
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.SquareClasses
feit_assert_only_standard_axioms Feit.OddOrthogonalSpinorTorusR34.torus
feit_assert_module_axioms Feit.OddClassicalC4LowerR34
feit_assert_module_axioms Feit.OddClassicalDiagonalJoinR34
feit_assert_module_axioms Feit.OddOrthogonalNormCoordinatesR34
feit_assert_module_axioms Feit.OddOrthogonalThirdTorusR34
feit_assert_module_axioms Feit.OddOrthogonalSpinorTorusR34
feit_assert_module_axioms Feit.TorusGeneratedLineExtensionR19
