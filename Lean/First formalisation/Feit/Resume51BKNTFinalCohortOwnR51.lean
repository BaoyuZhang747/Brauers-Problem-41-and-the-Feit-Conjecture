import Feit.AxiomGate
import Feit.BKNTOriginalFiniteSystemsR51
import Feit.BKNTOriginalNormalCoordinatesR51
import Feit.BKNTOriginalMatchedReturnsR51
import Feit.BKNTOriginalFiniteRealizationR51

/-! First audit of the four final TYPEA original finite-cover and normal-coordinate
joins. Earlier twelve modules and ROOT helper audits are retained, never replayed.
All selected values are new; direct-conclusion controls are necessary checks,
not claims of complete hypothesis independence. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.BKNTOriginalFiniteSystemsR51.Normal,
      `Feit.BKNTOriginalFiniteSystemsR51.Lower,
      `Feit.BKNTOriginalFiniteSystemsR51.Coefficients,
      `Feit.BKNTOriginalFiniteSystemsR51.factor,
      `Feit.BKNTOriginalFiniteSystemsR51.coefficientInclusion,
      `Feit.BKNTOriginalFiniteSystemsR51.factor_apply,
      `Feit.BKNTOriginalFiniteSystemsR51.upper,
      `Feit.BKNTOriginalFiniteSystemsR51.lower,
      `Feit.BKNTOriginalFiniteSystemsR51.upper_one,
      `Feit.BKNTOriginalFiniteSystemsR51.lower_one,
      `Feit.BKNTOriginalFiniteSystemsR51.upper_multiplication,
      `Feit.BKNTOriginalFiniteSystemsR51.lower_multiplication,
      `Feit.BKNTOriginalFiniteSystemsR51.upper_affords,
      `Feit.BKNTOriginalFiniteSystemsR51.lower_affords,
      `Feit.BKNTOriginalNormalCoordinatesR51.originalNormalEquiv,
      `Feit.BKNTOriginalNormalCoordinatesR51.original_normal_character,
      `Feit.BKNTOriginalNormalCoordinatesR51.original_normal_action,
      `Feit.BKNTOriginalNormalCoordinatesR51.original_normal_full_actor,
      `Feit.BKNTOriginalMatchedReturnsR51.original_same_matched_returns,
      `Feit.BKNTOriginalFiniteRealizationR51.original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.BKNTOriginalFiniteSystemsR51
feit_assert_module_axioms Feit.BKNTOriginalNormalCoordinatesR51
feit_assert_module_axioms Feit.BKNTOriginalMatchedReturnsR51
feit_assert_module_axioms Feit.BKNTOriginalFiniteRealizationR51
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalFiniteSystemsR51.factor_apply
feit_report_type Feit.BKNTOriginalFiniteSystemsR51.factor_apply
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalFiniteSystemsR51.upper_multiplication
feit_report_type Feit.BKNTOriginalFiniteSystemsR51.upper_multiplication
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalFiniteSystemsR51.lower_multiplication
feit_report_type Feit.BKNTOriginalFiniteSystemsR51.lower_multiplication
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalFiniteSystemsR51.upper_affords
feit_report_type Feit.BKNTOriginalFiniteSystemsR51.upper_affords
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalFiniteSystemsR51.lower_affords
feit_report_type Feit.BKNTOriginalFiniteSystemsR51.lower_affords
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalNormalCoordinatesR51.original_normal_character
feit_report_type Feit.BKNTOriginalNormalCoordinatesR51.original_normal_character
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalNormalCoordinatesR51.original_normal_full_actor
feit_report_type Feit.BKNTOriginalNormalCoordinatesR51.original_normal_full_actor
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalMatchedReturnsR51.original_same_matched_returns
feit_report_type Feit.BKNTOriginalMatchedReturnsR51.original_same_matched_returns
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalFiniteRealizationR51.original_realization
feit_report_type Feit.BKNTOriginalFiniteRealizationR51.original_realization

#print Feit.BKNTOriginalFiniteSystemsR51.factor
#print Feit.BKNTOriginalNormalCoordinatesR51.originalNormalEquiv
#print Feit.BKNTOriginalFiniteRealizationR51.original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.BKNTOriginalFiniteSystemsR51, `Feit.BKNTOriginalNormalCoordinatesR51, `Feit.BKNTOriginalMatchedReturnsR51, `Feit.BKNTOriginalFiniteRealizationR51] do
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
