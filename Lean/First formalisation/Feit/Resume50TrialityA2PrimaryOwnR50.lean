import Feit.AxiomGate
import Feit.TrialityA2OriginalPrimaryDataR50
import Feit.TrialityA2OriginalPrimaryMatchedR50

/-! First focused audit of the two new T4 primary modules only.
The same original normalizer membership/Levi preservation and exact positive
parameter-line covariance remain explicit source applications. Limited
direct controls do not prove those applications. No old proofs replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityA2OriginalPrimaryDataR50.original_cofactor_even,
      `Feit.TrialityA2OriginalPrimaryDataR50.original_parameter_primary_fixed,
      `Feit.TrialityA2OriginalPrimaryDataR50.original_primary_projection,
      `Feit.TrialityA2OriginalPrimaryDataR50.original_primary_data,
      `Feit.TrialityA2OriginalPrimaryDataR50.original_primary_eta_invariant,
      `Feit.TrialityA2OriginalPrimaryDataR50.original_factors_complement,
      `Feit.TrialityA2OriginalPrimaryMatchedR50.original_even_from_literal_primary] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityA2OriginalPrimaryDataR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalPrimaryDataR50.original_cofactor_even
feit_report_type Feit.TrialityA2OriginalPrimaryDataR50.original_cofactor_even
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalPrimaryDataR50.original_parameter_primary_fixed
feit_report_type Feit.TrialityA2OriginalPrimaryDataR50.original_parameter_primary_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalPrimaryDataR50.original_primary_projection
feit_report_type Feit.TrialityA2OriginalPrimaryDataR50.original_primary_projection
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalPrimaryDataR50.original_primary_data
feit_report_type Feit.TrialityA2OriginalPrimaryDataR50.original_primary_data
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalPrimaryDataR50.original_primary_eta_invariant
feit_report_type Feit.TrialityA2OriginalPrimaryDataR50.original_primary_eta_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalPrimaryDataR50.original_factors_complement
feit_report_type Feit.TrialityA2OriginalPrimaryDataR50.original_factors_complement
feit_assert_module_axioms Feit.TrialityA2OriginalPrimaryMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityA2OriginalPrimaryMatchedR50.original_even_from_literal_primary
feit_report_type Feit.TrialityA2OriginalPrimaryMatchedR50.original_even_from_literal_primary

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityA2OriginalPrimaryDataR50, `Feit.TrialityA2OriginalPrimaryMatchedR50] do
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
