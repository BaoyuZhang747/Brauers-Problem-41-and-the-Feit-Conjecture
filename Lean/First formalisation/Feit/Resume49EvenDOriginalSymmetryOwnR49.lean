import Feit.AxiomGate
import Feit.EvenDOriginalRationalSymmetryR49
import Feit.EvenDOriginalGraphSymmetryR49

/-! New-only literal original symmetry and rational-vector selection.
Eight stored values, seven limited direct controls, two module gates and
inventories, four qualified20k type reports. Actual rational one-space,
polar/Dickson/graph source applications remain separate; no old root,
cocharacter, finite-properness or reflection audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalRationalSymmetryR49.symmetry,
    `Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_involutive,
    `Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_isometry,
    `Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_centralizes,
    `Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_displacement_rank,
    `Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_dickson_one,
    `Feit.EvenDOriginalGraphSymmetryR49.original_nonsingular_one_space_vector,
    `Feit.EvenDOriginalGraphSymmetryR49.original_rational_odd_symmetry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalRationalSymmetryR49
feit_assert_module_axioms Feit.EvenDOriginalGraphSymmetryR49
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_involutive
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_isometry
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_centralizes
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_displacement_rank
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_dickson_one
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphSymmetryR49.original_nonsingular_one_space_vector
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphSymmetryR49.original_rational_odd_symmetry
feit_report_type Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_isometry
feit_report_type Feit.EvenDOriginalRationalSymmetryR49.original_symmetry_dickson_one
feit_report_type Feit.EvenDOriginalGraphSymmetryR49.original_nonsingular_one_space_vector
feit_report_type Feit.EvenDOriginalGraphSymmetryR49.original_rational_odd_symmetry

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalRationalSymmetryR49,
    `Feit.EvenDOriginalGraphSymmetryR49] do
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
