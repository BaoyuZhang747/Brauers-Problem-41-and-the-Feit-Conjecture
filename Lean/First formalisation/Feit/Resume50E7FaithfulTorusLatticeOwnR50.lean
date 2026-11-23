import Feit.AxiomGate
import Feit.E7FaithfulOriginalTorusLatticeR50

/-! First new-only audit of the literal original two-dimensional parity
lattice and monomials:17 stored values,10 limited controls,one module gate
and inventory,four qualified20k type reports,two definition prints.
Actual geometric torus/central-product attachment remains separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7FaithfulOriginalTorusLatticeR50.characterLattice,
      `Feit.E7FaithfulOriginalTorusLatticeR50.basisEquiv,
      `Feit.E7FaithfulOriginalTorusLatticeR50.integralBasisEquiv,
      `Feit.E7FaithfulOriginalTorusLatticeR50.coordinates,
      `Feit.E7FaithfulOriginalTorusLatticeR50.quotientCharacter,
      `Feit.E7FaithfulOriginalTorusLatticeR50.monomial,
      `Feit.E7FaithfulOriginalTorusLatticeR50.coverCoordinates,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_coordinate_reconstruction,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_basis_vectors,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_coordinates,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_quotient_coordinates,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_quotient_monomial,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_cover_quotient,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_scalar_coordinates,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_scalar_character,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_quotient_kernel,
      `Feit.E7FaithfulOriginalTorusLatticeR50.original_positive_power_coordinates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7FaithfulOriginalTorusLatticeR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_coordinate_reconstruction
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_basis_vectors
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_quotient_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_quotient_monomial
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_cover_quotient
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_scalar_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_scalar_character
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_quotient_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E7FaithfulOriginalTorusLatticeR50.original_positive_power_coordinates
feit_report_type Feit.E7FaithfulOriginalTorusLatticeR50.basisEquiv
feit_report_type Feit.E7FaithfulOriginalTorusLatticeR50.original_quotient_monomial
feit_report_type Feit.E7FaithfulOriginalTorusLatticeR50.original_scalar_coordinates
feit_report_type Feit.E7FaithfulOriginalTorusLatticeR50.original_positive_power_coordinates
#print Feit.E7FaithfulOriginalTorusLatticeR50.characterLattice
#print Feit.E7FaithfulOriginalTorusLatticeR50.monomial

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E7FaithfulOriginalTorusLatticeR50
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
