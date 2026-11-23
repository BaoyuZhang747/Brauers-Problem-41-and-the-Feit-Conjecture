import Feit.AxiomGate
import Feit.E8OddInertiaOriginalParameterR51
import Feit.E8OddInertiaOriginalRealLabelsR51

/-! First new-only audit of the two original odd-inertia parameter and
real-label joins. The earlier finite cases audit is not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E8OddInertiaOriginalParameterR51.original_prime_field_fixed,
      `Feit.E8OddInertiaOriginalParameterR51.original_prime_split_standardization,
      `Feit.E8OddInertiaOriginalParameterR51.original_split_centre_residue,
      `Feit.E8OddInertiaOriginalParameterR51.original_nonsplit_centre_residue,
      `Feit.E8OddInertiaOriginalRealLabelsR51.original_unipotent_real] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8OddInertiaOriginalParameterR51
feit_assert_module_axioms Feit.E8OddInertiaOriginalRealLabelsR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalParameterR51.original_prime_field_fixed
feit_report_type Feit.E8OddInertiaOriginalParameterR51.original_prime_field_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalParameterR51.original_prime_split_standardization
feit_report_type Feit.E8OddInertiaOriginalParameterR51.original_prime_split_standardization
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalParameterR51.original_split_centre_residue
feit_report_type Feit.E8OddInertiaOriginalParameterR51.original_split_centre_residue
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalParameterR51.original_nonsplit_centre_residue
feit_report_type Feit.E8OddInertiaOriginalParameterR51.original_nonsplit_centre_residue
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalRealLabelsR51.original_unipotent_real
feit_report_type Feit.E8OddInertiaOriginalRealLabelsR51.original_unipotent_real
#print Feit.E8OddInertiaOriginalParameterR51.original_nonsplit_centre_residue
#print Feit.E8OddInertiaOriginalRealLabelsR51.original_unipotent_real

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8OddInertiaOriginalParameterR51,
      `Feit.E8OddInertiaOriginalRealLabelsR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
