import Feit.AxiomGate
import Feit.TrialityOriginalA2NormalizerCoordinatesR51

/-! First new-only audit of the original T4 reflection and central-plane calculation. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.reflection13,
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.reflection24plus,
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.reflection24minus,
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.normalizerWord,
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.centralPlane,
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.subsystemBase,
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_matrix,
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_central_plane,
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_inverts_centre,
      `Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_swaps_base] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalA2NormalizerCoordinatesR51
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_central_plane
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_inverts_centre
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_swaps_base
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.reflection13
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.reflection24plus
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.reflection24minus
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.normalizerWord
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.centralPlane
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.subsystemBase
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_matrix
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_central_plane
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_inverts_centre
feit_report_type Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_swaps_base
#print Feit.TrialityOriginalA2NormalizerCoordinatesR51.original_word_inverts_centre

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalA2NormalizerCoordinatesR51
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
