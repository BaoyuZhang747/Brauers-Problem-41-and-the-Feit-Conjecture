import Feit.AxiomGate
import Feit.OddSymplecticRotation2R34
import Feit.OddSymplecticDescent2R34
import Feit.OddSymplecticNorm2R34
import Feit.OddSymplecticTwoPlaneR34
import Feit.OddSymplecticTorusR34

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.OddSymplecticRotation2R34.rotation2_commutes_quarter
  unless declaration.toString == "Feit.OddSymplecticRotation2R34.rotation2_commutes_quarter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticRotation2R34.rotation2_neg_one
  unless declaration.toString == "Feit.OddSymplecticRotation2R34.rotation2_neg_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticRotation2R34.rotation2_covariance
  unless declaration.toString == "Feit.OddSymplecticRotation2R34.rotation2_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticDescent2R34.slMap_injective
  unless declaration.toString == "Feit.OddSymplecticDescent2R34.slMap_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticDescent2R34.exists_sl_of_entries
  unless declaration.toString == "Feit.OddSymplecticDescent2R34.exists_sl_of_entries" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticDescent2R34.exists_sl_of_fixed
  unless declaration.toString == "Feit.OddSymplecticDescent2R34.exists_sl_of_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticDescent2R34.descend_map
  unless declaration.toString == "Feit.OddSymplecticDescent2R34.descend_map" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticDescent2R34.descend_equivariant
  unless declaration.toString == "Feit.OddSymplecticDescent2R34.descend_equivariant" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticDescent2R34.descend_commutes
  unless declaration.toString == "Feit.OddSymplecticDescent2R34.descend_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticDescent2R34.descend_value
  unless declaration.toString == "Feit.OddSymplecticDescent2R34.descend_value" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticNorm2R34.map_quarter
  unless declaration.toString == "Feit.OddSymplecticNorm2R34.map_quarter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticNorm2R34.descend_rotation_coordinates
  unless declaration.toString == "Feit.OddSymplecticNorm2R34.descend_rotation_coordinates" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticNorm2R34.original_lower
  unless declaration.toString == "Feit.OddSymplecticNorm2R34.original_lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTwoPlaneR34.first_scalar_same
  unless declaration.toString == "Feit.OddSymplecticTwoPlaneR34.first_scalar_same" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTwoPlaneR34.first_simultaneous_eq_one
  unless declaration.toString == "Feit.OddSymplecticTwoPlaneR34.first_simultaneous_eq_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTwoPlaneR34.first_injective
  unless declaration.toString == "Feit.OddSymplecticTwoPlaneR34.first_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTwoPlaneR34.first_simultaneous_disjoint
  unless declaration.toString == "Feit.OddSymplecticTwoPlaneR34.first_simultaneous_disjoint" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTwoPlaneR34.first_simultaneous_commute
  unless declaration.toString == "Feit.OddSymplecticTwoPlaneR34.first_simultaneous_commute" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTorusR34.split_det_surjective
  unless declaration.toString == "Feit.OddSymplecticTorusR34.split_det_surjective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTorusR34.nonsplit_det_surjective
  unless declaration.toString == "Feit.OddSymplecticTorusR34.nonsplit_det_surjective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTorusR34.kernel_torus_cover
  unless declaration.toString == "Feit.OddSymplecticTorusR34.kernel_torus_cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTorusR34.torus_abelian
  unless declaration.toString == "Feit.OddSymplecticTorusR34.torus_abelian" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTorusR34.torus_field_stable
  unless declaration.toString == "Feit.OddSymplecticTorusR34.torus_field_stable" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTorusR34.rotation_matrices_commute
  unless declaration.toString == "Feit.OddSymplecticTorusR34.rotation_matrices_commute" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticRotation2R34.rotation2
  unless declaration.toString == "Feit.OddSymplecticRotation2R34.rotation2" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticRotation2R34.rotation2Hom
  unless declaration.toString == "Feit.OddSymplecticRotation2R34.rotation2Hom" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticDescent2R34.descend
  unless declaration.toString == "Feit.OddSymplecticDescent2R34.descend" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticNorm2R34.RotationCoordinates
  unless declaration.toString == "Feit.OddSymplecticNorm2R34.RotationCoordinates" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTwoPlaneR34.firstMatrix
  unless declaration.toString == "Feit.OddSymplecticTwoPlaneR34.firstMatrix" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTwoPlaneR34.sameMatrix
  unless declaration.toString == "Feit.OddSymplecticTwoPlaneR34.sameMatrix" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTorusR34.SquareClasses
  unless declaration.toString == "Feit.OddSymplecticTorusR34.SquareClasses" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.OddSymplecticTorusR34.torus
  unless declaration.toString == "Feit.OddSymplecticTorusR34.torus" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.OddSymplecticRotation2R34, `Feit.OddSymplecticDescent2R34, `Feit.OddSymplecticNorm2R34, `Feit.OddSymplecticTwoPlaneR34, `Feit.OddSymplecticTorusR34] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticRotation2R34.rotation2_commutes_quarter
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticRotation2R34.rotation2_neg_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticRotation2R34.rotation2_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticDescent2R34.slMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticDescent2R34.exists_sl_of_entries
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticDescent2R34.exists_sl_of_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticDescent2R34.descend_map
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticDescent2R34.descend_equivariant
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticDescent2R34.descend_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticDescent2R34.descend_value
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticNorm2R34.map_quarter
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticNorm2R34.descend_rotation_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticNorm2R34.original_lower
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTwoPlaneR34.first_scalar_same
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTwoPlaneR34.first_simultaneous_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTwoPlaneR34.first_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTwoPlaneR34.first_simultaneous_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTwoPlaneR34.first_simultaneous_commute
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTorusR34.split_det_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTorusR34.nonsplit_det_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTorusR34.kernel_torus_cover
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTorusR34.torus_abelian
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTorusR34.torus_field_stable
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticTorusR34.rotation_matrices_commute
run_cmd do
  let declaration := `Feit.OddSymplecticNorm2R34.original_lower
  unless declaration.toString == "Feit.OddSymplecticNorm2R34.original_lower" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.OddSymplecticTwoPlaneR34.first_simultaneous_disjoint
  unless declaration.toString == "Feit.OddSymplecticTwoPlaneR34.first_simultaneous_disjoint" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.OddSymplecticTorusR34.kernel_torus_cover
  unless declaration.toString == "Feit.OddSymplecticTorusR34.kernel_torus_cover" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddSymplecticRotation2R34.rotation2"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddSymplecticRotation2R34.rotation2
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddSymplecticRotation2R34.rotation2"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddSymplecticRotation2R34.rotation2Hom"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddSymplecticRotation2R34.rotation2Hom
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddSymplecticRotation2R34.rotation2Hom"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddSymplecticDescent2R34.descend"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddSymplecticDescent2R34.descend
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddSymplecticDescent2R34.descend"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddSymplecticNorm2R34.RotationCoordinates"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddSymplecticNorm2R34.RotationCoordinates
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddSymplecticNorm2R34.RotationCoordinates"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddSymplecticTwoPlaneR34.firstMatrix"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddSymplecticTwoPlaneR34.firstMatrix
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddSymplecticTwoPlaneR34.firstMatrix"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddSymplecticTwoPlaneR34.sameMatrix"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddSymplecticTwoPlaneR34.sameMatrix
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddSymplecticTwoPlaneR34.sameMatrix"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddSymplecticTorusR34.SquareClasses"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddSymplecticTorusR34.SquareClasses
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddSymplecticTorusR34.SquareClasses"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OddSymplecticTorusR34.torus"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OddSymplecticTorusR34.torus
run_cmd do
  logInfo "FEIT_BODY_END Feit.OddSymplecticTorusR34.torus"
feit_assert_only_standard_axioms Feit.OddSymplecticRotation2R34.rotation2_commutes_quarter
feit_assert_only_standard_axioms Feit.OddSymplecticRotation2R34.rotation2_neg_one
feit_assert_only_standard_axioms Feit.OddSymplecticRotation2R34.rotation2_covariance
feit_assert_only_standard_axioms Feit.OddSymplecticDescent2R34.slMap_injective
feit_assert_only_standard_axioms Feit.OddSymplecticDescent2R34.exists_sl_of_entries
feit_assert_only_standard_axioms Feit.OddSymplecticDescent2R34.exists_sl_of_fixed
feit_assert_only_standard_axioms Feit.OddSymplecticDescent2R34.descend_map
feit_assert_only_standard_axioms Feit.OddSymplecticDescent2R34.descend_equivariant
feit_assert_only_standard_axioms Feit.OddSymplecticDescent2R34.descend_commutes
feit_assert_only_standard_axioms Feit.OddSymplecticDescent2R34.descend_value
feit_assert_only_standard_axioms Feit.OddSymplecticNorm2R34.map_quarter
feit_assert_only_standard_axioms Feit.OddSymplecticNorm2R34.descend_rotation_coordinates
feit_assert_only_standard_axioms Feit.OddSymplecticNorm2R34.original_lower
feit_assert_only_standard_axioms Feit.OddSymplecticTwoPlaneR34.first_scalar_same
feit_assert_only_standard_axioms Feit.OddSymplecticTwoPlaneR34.first_simultaneous_eq_one
feit_assert_only_standard_axioms Feit.OddSymplecticTwoPlaneR34.first_injective
feit_assert_only_standard_axioms Feit.OddSymplecticTwoPlaneR34.first_simultaneous_disjoint
feit_assert_only_standard_axioms Feit.OddSymplecticTwoPlaneR34.first_simultaneous_commute
feit_assert_only_standard_axioms Feit.OddSymplecticTorusR34.split_det_surjective
feit_assert_only_standard_axioms Feit.OddSymplecticTorusR34.nonsplit_det_surjective
feit_assert_only_standard_axioms Feit.OddSymplecticTorusR34.kernel_torus_cover
feit_assert_only_standard_axioms Feit.OddSymplecticTorusR34.torus_abelian
feit_assert_only_standard_axioms Feit.OddSymplecticTorusR34.torus_field_stable
feit_assert_only_standard_axioms Feit.OddSymplecticTorusR34.rotation_matrices_commute
feit_assert_only_standard_axioms Feit.OddSymplecticRotation2R34.rotation2
feit_assert_only_standard_axioms Feit.OddSymplecticRotation2R34.rotation2Hom
feit_assert_only_standard_axioms Feit.OddSymplecticDescent2R34.descend
feit_assert_only_standard_axioms Feit.OddSymplecticNorm2R34.RotationCoordinates
feit_assert_only_standard_axioms Feit.OddSymplecticTwoPlaneR34.firstMatrix
feit_assert_only_standard_axioms Feit.OddSymplecticTwoPlaneR34.sameMatrix
feit_assert_only_standard_axioms Feit.OddSymplecticTorusR34.SquareClasses
feit_assert_only_standard_axioms Feit.OddSymplecticTorusR34.torus
feit_assert_module_axioms Feit.OddSymplecticRotation2R34
feit_assert_module_axioms Feit.OddSymplecticDescent2R34
feit_assert_module_axioms Feit.OddSymplecticNorm2R34
feit_assert_module_axioms Feit.OddSymplecticTwoPlaneR34
feit_assert_module_axioms Feit.OddSymplecticTorusR34
