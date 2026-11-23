import Feit.AxiomGate
import Feit.TrialityOriginalDualCentralizerR51

/-! First new-only actual dual centralizer audit. Prior coordinate audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.TrialityOriginalDualCentralizerR51.dual_alpha_bijective,
    `Feit.TrialityOriginalDualCentralizerR51.coordinates,
    `Feit.TrialityOriginalDualCentralizerR51.coordinates_injective,
    `Feit.TrialityOriginalDualCentralizerR51.coordinates_dual_tuple,
    `Feit.TrialityOriginalDualCentralizerR51.dualLeviPoints,
    `Feit.TrialityOriginalDualCentralizerR51.original_product_centralizer,
    `Feit.TrialityOriginalDualCentralizerR51.original_full_centralizer_le,
    `Feit.TrialityOriginalDualCentralizerR51.original_fixed_parameter_centralizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalDualCentralizerR51
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCentralizerR51.dual_alpha_bijective
feit_report_type Feit.TrialityOriginalDualCentralizerR51.dual_alpha_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCentralizerR51.coordinates_injective
feit_report_type Feit.TrialityOriginalDualCentralizerR51.coordinates_injective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCentralizerR51.coordinates_dual_tuple
feit_report_type Feit.TrialityOriginalDualCentralizerR51.coordinates_dual_tuple
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCentralizerR51.original_product_centralizer
feit_report_type Feit.TrialityOriginalDualCentralizerR51.original_product_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCentralizerR51.original_full_centralizer_le
feit_report_type Feit.TrialityOriginalDualCentralizerR51.original_full_centralizer_le
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalDualCentralizerR51.original_fixed_parameter_centralizer
feit_report_type Feit.TrialityOriginalDualCentralizerR51.original_fixed_parameter_centralizer
feit_report_type Feit.TrialityOriginalDualCentralizerR51.coordinates
feit_report_type Feit.TrialityOriginalDualCentralizerR51.dualLeviPoints

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalDualCentralizerR51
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
