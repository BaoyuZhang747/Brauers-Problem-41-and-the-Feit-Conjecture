import Feit.AxiomGate
import Feit.E8A4OriginalLatticeCoordinatesR50
import Feit.E8A4OriginalRootTransportR50

/-! First audit of same-lattice coordinates and original root-word transport.
No canonical root proof or previous lattice audit is replayed.
Original basis/evaluation/normalizer source applicability remains separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E8A4OriginalLatticeCoordinatesR50.Normalization,
      `Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_STRUCTURAL_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source/constructor type contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[
      `Feit.E8A4OriginalLatticeCoordinatesR50.positive_preimage,
      `Feit.E8A4OriginalLatticeCoordinatesR50.negative_preimage,
      `Feit.E8A4OriginalLatticeCoordinatesR50.originalNormalization,
      `Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.quotientEquiv,
      `Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.quotientEquiv_mk,
      `Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.original_quotient_card,
      `Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.original_turn_square,
      `Feit.E8A4OriginalRootTransportR50.originalWord,
      `Feit.E8A4OriginalRootTransportR50.originalWord_cons,
      `Feit.E8A4OriginalRootTransportR50.original_word_covariance,
      `Feit.E8A4OriginalRootTransportR50.model_word_norm,
      `Feit.E8A4OriginalRootTransportR50.original_word_root,
      `Feit.E8A4OriginalRootTransportR50.original_model_root,
      `Feit.E8A4OriginalRootTransportR50.original_root_iff,
      `Feit.E8A4OriginalRootTransportR50.original_norm_two_iff] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4OriginalLatticeCoordinatesR50
feit_assert_module_axioms Feit.E8A4OriginalRootTransportR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalLatticeCoordinatesR50.positive_preimage
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalLatticeCoordinatesR50.negative_preimage
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.quotientEquiv_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.original_quotient_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.original_turn_square
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRootTransportR50.originalWord_cons
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRootTransportR50.original_word_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRootTransportR50.model_word_norm
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRootTransportR50.original_word_root
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRootTransportR50.original_model_root
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRootTransportR50.original_root_iff
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRootTransportR50.original_norm_two_iff
feit_report_type Feit.E8A4OriginalLatticeCoordinatesR50.Normalization
feit_report_type Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.mk
feit_report_type Feit.E8A4OriginalLatticeCoordinatesR50.positive_preimage
feit_report_type Feit.E8A4OriginalLatticeCoordinatesR50.negative_preimage
feit_report_type Feit.E8A4OriginalLatticeCoordinatesR50.originalNormalization
feit_report_type Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.quotientEquiv
feit_report_type Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.quotientEquiv_mk
feit_report_type Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.original_quotient_card
feit_report_type Feit.E8A4OriginalLatticeCoordinatesR50.Normalization.original_turn_square
feit_report_type Feit.E8A4OriginalRootTransportR50.originalWord
feit_report_type Feit.E8A4OriginalRootTransportR50.originalWord_cons
feit_report_type Feit.E8A4OriginalRootTransportR50.original_word_covariance
feit_report_type Feit.E8A4OriginalRootTransportR50.model_word_norm
feit_report_type Feit.E8A4OriginalRootTransportR50.original_word_root
feit_report_type Feit.E8A4OriginalRootTransportR50.original_model_root
feit_report_type Feit.E8A4OriginalRootTransportR50.original_root_iff
feit_report_type Feit.E8A4OriginalRootTransportR50.original_norm_two_iff
#print Feit.E8A4OriginalLatticeCoordinatesR50.originalNormalization
#print Feit.E8A4OriginalRootTransportR50.original_root_iff

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4OriginalLatticeCoordinatesR50, `Feit.E8A4OriginalRootTransportR50] do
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
