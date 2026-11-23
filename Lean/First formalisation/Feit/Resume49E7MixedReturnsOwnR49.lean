import Feit.AxiomGate
import Feit.E7MixedOriginalLowerGaloisR49
import Feit.E7MixedOriginalPhaseReturnsR49
import Feit.E7MixedOriginalIndexR49
import Feit.E7MixedOriginalCarrierGeometryR49

/-! New-only audit of same-X Galois returns, the literal mixed index,
and original carrier geometry. Four modules only; all original source
and final composition qualifications remain explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalLowerGaloisR49.ratio,
      `Feit.E7MixedOriginalLowerGaloisR49.return_of_generator,
      `Feit.E7MixedOriginalLowerGaloisR49.scalar_ratio_cocycle,
      `Feit.E7MixedOriginalLowerGaloisR49.all_original_returns,
      `Feit.E7MixedOriginalPhaseReturnsR49.fixed_unit_of_period,
      `Feit.E7MixedOriginalPhaseReturnsR49.exists_original_phase_returns,
      `Feit.E7MixedOriginalIndexR49.index,
      `Feit.E7MixedOriginalIndexR49.odd_of_residue,
      `Feit.E7MixedOriginalIndexR49.index_positive,
      `Feit.E7MixedOriginalIndexR49.twenty_four_dvd,
      `Feit.E7MixedOriginalIndexR49.eta_period_dvd,
      `Feit.E7MixedOriginalIndexR49.four_dvd,
      `Feit.E7MixedOriginalIndexR49.index_coprime,
      `Feit.E7MixedOriginalIndexR49.index_dvd_quadratic,
      `Feit.E7MixedOriginalCarrierGeometryR49.original_intersection,
      `Feit.E7MixedOriginalCarrierGeometryR49.original_cover_and_proper,
      `Feit.E7MixedOriginalCarrierGeometryR49.original_base_normal,
      `Feit.E7MixedOriginalCarrierGeometryR49.original_monomial_words] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalLowerGaloisR49
feit_assert_module_axioms Feit.E7MixedOriginalPhaseReturnsR49
feit_assert_module_axioms Feit.E7MixedOriginalIndexR49
feit_assert_module_axioms Feit.E7MixedOriginalCarrierGeometryR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLowerGaloisR49.return_of_generator
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLowerGaloisR49.scalar_ratio_cocycle
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLowerGaloisR49.all_original_returns
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPhaseReturnsR49.fixed_unit_of_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPhaseReturnsR49.exists_original_phase_returns
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalIndexR49.odd_of_residue
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalIndexR49.index_positive
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalIndexR49.twenty_four_dvd
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalIndexR49.eta_period_dvd
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalIndexR49.four_dvd
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalIndexR49.index_coprime
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalIndexR49.index_dvd_quadratic
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCarrierGeometryR49.original_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCarrierGeometryR49.original_cover_and_proper
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCarrierGeometryR49.original_base_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCarrierGeometryR49.original_monomial_words
feit_report_type Feit.E7MixedOriginalLowerGaloisR49.all_original_returns
feit_report_type Feit.E7MixedOriginalPhaseReturnsR49.exists_original_phase_returns
feit_report_type Feit.E7MixedOriginalIndexR49.index_dvd_quadratic
feit_report_type Feit.E7MixedOriginalCarrierGeometryR49.original_monomial_words

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalLowerGaloisR49, `Feit.E7MixedOriginalPhaseReturnsR49, `Feit.E7MixedOriginalIndexR49, `Feit.E7MixedOriginalCarrierGeometryR49] do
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
