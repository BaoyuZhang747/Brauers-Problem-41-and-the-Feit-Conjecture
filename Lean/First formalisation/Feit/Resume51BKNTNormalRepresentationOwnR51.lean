import Feit.AxiomGate
import Feit.BKNTOriginalNormalRepresentationR51

/-! First focused audit of the actual original BKNT normal representation adapter.
Only the new stored values are selected; retained normal and Schur theory is reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.BKNTOriginalNormalRepresentationR51.normalMatrices,
    `Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation,
    `Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_matrix,
    `Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_character,
    `Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_complex_character,
    `Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_complex_irreducible,
    `Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_embedding_irreducible,
    `Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_twisted_matrix,
    `Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_twisted_irreducible] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.BKNTOriginalNormalRepresentationR51
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_character
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_complex_character
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_complex_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_embedding_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_twisted_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_twisted_irreducible
feit_report_type Feit.BKNTOriginalNormalRepresentationR51.normalMatrices
feit_report_type Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation
feit_report_type Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_matrix
feit_report_type Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_character
feit_report_type Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_complex_character
feit_report_type Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_complex_irreducible
feit_report_type Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_embedding_irreducible
feit_report_type Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_twisted_matrix
feit_report_type Feit.BKNTOriginalNormalRepresentationR51.normalRepresentation_twisted_irreducible

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.BKNTOriginalNormalRepresentationR51] do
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
