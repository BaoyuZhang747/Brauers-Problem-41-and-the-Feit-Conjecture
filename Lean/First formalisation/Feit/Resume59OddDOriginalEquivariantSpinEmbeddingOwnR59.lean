import Feit.AxiomGate
import Feit.OddDOriginalEquivariantSpinEmbeddingR59

/-! Focused first-own of the original equivariant Spin embedding. Nine stored
exports, five theorem controls, nine individual telescopes and full optional-value
inventory. No original model inhabitant is constructed by this audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.diagonal_stable,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius_spin,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin_injective,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_model,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_bijective,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinEquivN] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalEquivariantSpinEmbeddingR59
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEquivariantSpinEmbeddingR59.diagonal_stable
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius_spin
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_model
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_bijective
feit_report_type Feit.OddDOriginalEquivariantSpinEmbeddingR59.diagonal_stable
#print Feit.OddDOriginalEquivariantSpinEmbeddingR59.diagonal_stable
feit_report_type Feit.OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius
#print Feit.OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius
feit_report_type Feit.OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius_spin
#print Feit.OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius_spin
feit_report_type Feit.OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin
#print Feit.OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin
feit_report_type Feit.OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin_injective
#print Feit.OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin_injective
feit_report_type Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN
#print Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN
feit_report_type Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_model
#print Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_model
feit_report_type Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_bijective
#print Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_bijective
feit_report_type Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinEquivN
#print Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinEquivN

-- No source structure is declared in this module; all nine exports are stored values.

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.diagonal_stable,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius_spin,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin_injective,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_model,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_bijective,
      `Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinEquivN] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalEquivariantSpinEmbeddingR59
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
