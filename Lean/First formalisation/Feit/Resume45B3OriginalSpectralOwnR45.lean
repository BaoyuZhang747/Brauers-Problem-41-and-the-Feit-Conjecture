import Feit.AxiomGate
import Feit.B3UnitaryFromSpectrumR45
import Feit.B3EighthResidualCasesR45
import Feit.B3EighthGramOrthogonalityR45

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Six new mathematical modules only:21 proposition controls plus one
serialized data residue map, three qualified type reports, six module gates
and inventories. The data map has no logical conclusion-premise gate.
No old audit replay; these checks do not prove original source applicability
or EighthSpectrum existence. Printed deep terms may be elided. -/

run_cmd do
  for declaration in #[`Feit.B3UnitaryFromSpectrumR45.original_realization, `Feit.B3EighthSpectralDimensionsR45.multiplicity_total, `Feit.B3EighthSpectralDimensionsR45.multiplicity_positive, `Feit.B3EighthSpectralDimensionsR45.primitive_exponent, `Feit.B3EighthSpectralDimensionsR45.primitive_four_and_residual_three, `Feit.B3EighthSpectralDimensionsR45.original_dimensions, `Feit.B3EighthReciprocalSpectrumR45.reciprocal_matching, `Feit.B3EighthReciprocalSpectrumR45.reciprocal_multiplicity, `Feit.B3EighthReciprocalSpectrumR45.original_dimensions, `Feit.B3EighthOriginalDimensionsR45.eigenvalue_multiplicity, `Feit.B3EighthOriginalDimensionsR45.original_frobenius_multiplicity, `Feit.B3EighthOriginalDimensionsR45.original_dimensions, `Feit.B3EighthGramOrthogonalityR45.reciprocal_of_nonzero, `Feit.B3EighthGramOrthogonalityR45.entry_zero_of_not_reciprocal, `Feit.B3EighthGramOrthogonalityR45.primitive_residual_orthogonal, `Feit.B3EighthGramOrthogonalityR45.first_orbit_isotropic, `Feit.B3EighthGramOrthogonalityR45.reciprocal_orbit_isotropic, `Feit.B3EighthResidualCasesR45.determinant_exponent, `Feit.B3EighthResidualCasesR45.residual_cases, `Feit.B3EighthResidualCasesR45.diagonal_determinant, `Feit.B3EighthResidualCasesR45.original_residual_cases, `Feit.B3EighthSpectralDimensionsR45.residue] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3UnitaryFromSpectrumR45
feit_assert_module_axioms Feit.B3EighthSpectralDimensionsR45
feit_assert_module_axioms Feit.B3EighthReciprocalSpectrumR45
feit_assert_module_axioms Feit.B3EighthOriginalDimensionsR45
feit_assert_module_axioms Feit.B3EighthGramOrthogonalityR45
feit_assert_module_axioms Feit.B3EighthResidualCasesR45

feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFromSpectrumR45.original_realization
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthSpectralDimensionsR45.multiplicity_total
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthSpectralDimensionsR45.multiplicity_positive
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthSpectralDimensionsR45.primitive_exponent
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthSpectralDimensionsR45.primitive_four_and_residual_three
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthSpectralDimensionsR45.original_dimensions
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthReciprocalSpectrumR45.reciprocal_matching
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthReciprocalSpectrumR45.reciprocal_multiplicity
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthReciprocalSpectrumR45.original_dimensions
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthOriginalDimensionsR45.eigenvalue_multiplicity
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthOriginalDimensionsR45.original_frobenius_multiplicity
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthOriginalDimensionsR45.original_dimensions
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthGramOrthogonalityR45.reciprocal_of_nonzero
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthGramOrthogonalityR45.entry_zero_of_not_reciprocal
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthGramOrthogonalityR45.primitive_residual_orthogonal
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthGramOrthogonalityR45.first_orbit_isotropic
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthGramOrthogonalityR45.reciprocal_orbit_isotropic
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthResidualCasesR45.determinant_exponent
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthResidualCasesR45.residual_cases
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthResidualCasesR45.diagonal_determinant
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthResidualCasesR45.original_residual_cases

-- residue is data Nat -> Fin8; the logical-premise heuristic is inapplicable.

feit_report_type Feit.B3UnitaryFromSpectrumR45.original_realization
feit_report_type Feit.B3EighthOriginalDimensionsR45.original_dimensions
feit_report_type Feit.B3EighthResidualCasesR45.original_residual_cases

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3UnitaryFromSpectrumR45, `Feit.B3EighthSpectralDimensionsR45, `Feit.B3EighthReciprocalSpectrumR45, `Feit.B3EighthOriginalDimensionsR45, `Feit.B3EighthGramOrthogonalityR45, `Feit.B3EighthResidualCasesR45] do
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
