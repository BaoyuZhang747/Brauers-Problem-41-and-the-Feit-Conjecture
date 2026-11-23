import Feit.AxiomGate
import Feit.B3OriginalTorusCoordinatesR44
import Feit.B3FaithfulTorusSourceR44
import Feit.B3PairedUpperR44
import Feit.B3FaithfulFromPairedSourceR44
import Feit.B3RationalPairQuadraticR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Only twelve declarations in five new R44 torus/paired/rational-pair modules. -/

run_cmd do
  for declaration in #[`Feit.B3OriginalTorusCoordinatesR44.diagonalPoint, `Feit.B3OriginalTorusCoordinatesR44.diagonalPoint_fixed, `Feit.B3OriginalTorusCoordinatesR44.finiteDiagonal, `Feit.B3OriginalTorusCoordinatesR44.finiteDiagonal_val, `Feit.B3OriginalTorusCoordinatesR44.finiteDiagonal_fixed, `Feit.B3OriginalTorusCoordinatesR44.exists_fixed_diagonal_norm, `Feit.B3OriginalTorusCoordinatesR44.torus_root_commute, `Feit.B3FaithfulTorusSourceR44.original_realization, `Feit.B3PairedUpperR44.exists_same_upper, `Feit.B3FaithfulFromPairedSourceR44.original_realization, `Feit.B3RationalPairQuadraticR44.conjugate_mem_pair, `Feit.B3RationalPairQuadraticR44.finrank_le_two] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3OriginalTorusCoordinatesR44
feit_assert_module_axioms Feit.B3FaithfulTorusSourceR44
feit_assert_module_axioms Feit.B3PairedUpperR44
feit_assert_module_axioms Feit.B3FaithfulFromPairedSourceR44
feit_assert_module_axioms Feit.B3RationalPairQuadraticR44

feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalTorusCoordinatesR44.diagonalPoint
feit_report_type Feit.B3OriginalTorusCoordinatesR44.diagonalPoint
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalTorusCoordinatesR44.diagonalPoint_fixed
feit_report_type Feit.B3OriginalTorusCoordinatesR44.diagonalPoint_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalTorusCoordinatesR44.finiteDiagonal
feit_report_type Feit.B3OriginalTorusCoordinatesR44.finiteDiagonal
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalTorusCoordinatesR44.finiteDiagonal_val
feit_report_type Feit.B3OriginalTorusCoordinatesR44.finiteDiagonal_val
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalTorusCoordinatesR44.finiteDiagonal_fixed
feit_report_type Feit.B3OriginalTorusCoordinatesR44.finiteDiagonal_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalTorusCoordinatesR44.exists_fixed_diagonal_norm
feit_report_type Feit.B3OriginalTorusCoordinatesR44.exists_fixed_diagonal_norm
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalTorusCoordinatesR44.torus_root_commute
feit_report_type Feit.B3OriginalTorusCoordinatesR44.torus_root_commute
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulTorusSourceR44.original_realization
feit_report_type Feit.B3FaithfulTorusSourceR44.original_realization
feit_assert_no_direct_conclusion_hypothesis Feit.B3PairedUpperR44.exists_same_upper
feit_report_type Feit.B3PairedUpperR44.exists_same_upper
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulFromPairedSourceR44.original_realization
feit_report_type Feit.B3FaithfulFromPairedSourceR44.original_realization
feit_assert_no_direct_conclusion_hypothesis Feit.B3RationalPairQuadraticR44.conjugate_mem_pair
feit_report_type Feit.B3RationalPairQuadraticR44.conjugate_mem_pair
feit_assert_no_direct_conclusion_hypothesis Feit.B3RationalPairQuadraticR44.finrank_le_two
feit_report_type Feit.B3RationalPairQuadraticR44.finrank_le_two

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3OriginalTorusCoordinatesR44, `Feit.B3FaithfulTorusSourceR44, `Feit.B3PairedUpperR44, `Feit.B3FaithfulFromPairedSourceR44, `Feit.B3RationalPairQuadraticR44] do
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
