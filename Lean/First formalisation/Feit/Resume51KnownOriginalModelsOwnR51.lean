import Feit.AxiomGate
import Feit.BKNTKnownOriginalModelsR51

/-! First audit of the new known-family actual-model interface and its two
original endpoints. All serialized declarations in this new module are
checked; no retained family, transport or conversion audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.BKNTKnownOriginalModelsR51
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing module data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Placeholder in serialized type {declaration}"
    match info.value? (allowOpaque := true) with
    | some value =>
      logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
      unless !value.hasSorry && !value.hasSyntheticSorry do
        throwError "Placeholder in serialized value {declaration}"
    | none =>
      logInfo m!"FEIT_STRUCTURAL_TYPE_ONLY {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
  for declaration in #[
    `Feit.BKNTKnownOriginalModelsR51.original_known_families_inductive,
    `Feit.BKNTKnownOriginalModelsR51.original_known_families_have_source] do
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"

feit_assert_module_axioms Feit.BKNTKnownOriginalModelsR51
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTKnownOriginalModelsR51.original_known_families_inductive
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTKnownOriginalModelsR51.original_known_families_have_source
feit_report_type Feit.BKNTKnownOriginalModelsR51.PositiveParameter
feit_report_type Feit.BKNTKnownOriginalModelsR51.IsSporadicModel
feit_report_type Feit.BKNTKnownOriginalModelsR51.IsSuzukiModel
feit_report_type Feit.BKNTKnownOriginalModelsR51.IsReeModel
feit_report_type Feit.BKNTKnownOriginalModelsR51.IsKnownModel
feit_report_type Feit.BKNTKnownOriginalModelsR51.PublishedStrongInputs
feit_report_type Feit.BKNTKnownOriginalModelsR51.original_known_families_inductive
feit_report_type Feit.BKNTKnownOriginalModelsR51.original_known_families_have_source
