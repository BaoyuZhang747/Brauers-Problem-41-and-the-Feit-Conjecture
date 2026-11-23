import Feit.AxiomGate
import Feit.E8OriginalProperHCSupportR49

/-! New-only audit of the two original noncuspidality/proper-support deductions.
The retained component-cuspidality and finite classification proofs are not
replayed. Original parabolic/radical exhaustion and character-model source
applicability remain separate; type reports are bounded and direct-premise
controls are syntactic checks only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E8OriginalProperHCSupportR49.FactorModel,
    `Feit.E8OriginalProperHCSupportR49.FactorModel.mk,
    `Feit.E8OriginalProperHCSupportR49.Source,
    `Feit.E8OriginalProperHCSupportR49.Source.mk] do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Source type contains a placeholder: {declaration}"
    logInfo m!"FEIT_SOURCE_TYPE {declaration} typeSorry=false typeSynthetic=false"

run_cmd do
  for declaration in #[
    `Feit.E8OriginalProperHCSupportR49.original_character_not_cuspidal,
    `Feit.E8OriginalProperHCSupportR49.original_hc_support_proper] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8OriginalProperHCSupportR49
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalProperHCSupportR49.original_character_not_cuspidal
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalProperHCSupportR49.original_hc_support_proper
feit_report_type Feit.E8OriginalProperHCSupportR49.original_character_not_cuspidal
feit_report_type Feit.E8OriginalProperHCSupportR49.original_hc_support_proper

feit_report_type Feit.E8OriginalProperHCSupportR49.FactorModel.mk
feit_report_type Feit.E8OriginalProperHCSupportR49.Source.mk

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8OriginalProperHCSupportR49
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
