import Feit.AxiomGate
import Feit.E7MixedOriginalFiniteMatchedR50
import Feit.E7MixedOriginalPrimeSeparationR50
import Feit.E7MixedOriginalPropositionR50

/-! New-only three-module original mixed-E7 conclusion audit. The earlier
single finite-carrier audit was reviewed but never admitted. This cohort
checks the actual finite substitution, native sixth-coordinate separation,
and original generic proposition with d/j/b selected internally. No old replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalFiniteMatchedR50.original_finite_matched,
      `Feit.E7MixedOriginalPrimeSeparationR50.original_full_prime_image_disjoint,
      `Feit.E7MixedOriginalPrimeSeparationR50.original_lower_torus_disjoint,
      `Feit.E7MixedOriginalPropositionR50.original_mixed_proposition] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalFiniteMatchedR50
feit_assert_module_axioms Feit.E7MixedOriginalPrimeSeparationR50
feit_assert_module_axioms Feit.E7MixedOriginalPropositionR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteMatchedR50.original_finite_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPrimeSeparationR50.original_full_prime_image_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPrimeSeparationR50.original_lower_torus_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPropositionR50.original_mixed_proposition
feit_report_type Feit.E7MixedOriginalFiniteMatchedR50.original_finite_matched
feit_report_type Feit.E7MixedOriginalPrimeSeparationR50.original_full_prime_image_disjoint
feit_report_type Feit.E7MixedOriginalPrimeSeparationR50.original_lower_torus_disjoint
feit_report_type Feit.E7MixedOriginalPropositionR50.original_mixed_proposition
#print Feit.E7MixedOriginalPrimeSeparationR50.original_lower_torus_disjoint
#print Feit.E7MixedOriginalPropositionR50.original_mixed_proposition

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalFiniteMatchedR50,
      `Feit.E7MixedOriginalPrimeSeparationR50, `Feit.E7MixedOriginalPropositionR50] do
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
