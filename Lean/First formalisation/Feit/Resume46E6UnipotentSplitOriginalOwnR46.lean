import Feit.AxiomGate
import Feit.E6UnipotentSplitOriginalActorR46
import Feit.E6UnipotentSplitHCOriginalR46
import Feit.E6UnipotentSplitThirtyR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Three new split original join modules only. Ten serialized expressions
(eight proofs, two concrete equivalences), five limited direct-premise
controls, three module gates and inventories, and four qualified interface
reports. Source records have zero independent credit. This does not certify
all thirty source allocations or the complete Feit theorem. No old audit
is replayed. Admit only after all three new modules actually pass. -/
run_cmd do
  for declaration in #[`Feit.E6UnipotentSplitOriginalActorR46.originalDEquiv,
      `Feit.E6UnipotentSplitOriginalActorR46.originalTheta_value,
      `Feit.E6UnipotentSplitOriginalActorR46.originalTheta_field,
      `Feit.E6UnipotentSplitOriginalActorR46.quotientCoordinates,
      `Feit.E6UnipotentSplitOriginalActorR46.OriginalData.finish,
      `Feit.E6UnipotentSplitHCOriginalR46.original_nontoral_matched,
      `Feit.E6UnipotentSplitHCOriginalR46.original_toral_matched,
      `Feit.E6UnipotentSplitThirtyR46.RawCase.matched,
      `Feit.E6UnipotentSplitThirtyR46.label_card,
      `Feit.E6UnipotentSplitThirtyR46.original_split_thirty] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6UnipotentSplitOriginalActorR46
feit_assert_module_axioms Feit.E6UnipotentSplitHCOriginalR46
feit_assert_module_axioms Feit.E6UnipotentSplitThirtyR46
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentSplitOriginalActorR46.OriginalData.finish
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentSplitHCOriginalR46.original_nontoral_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentSplitHCOriginalR46.original_toral_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentSplitThirtyR46.RawCase.matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6UnipotentSplitThirtyR46.original_split_thirty
feit_report_type Feit.E6UnipotentSplitThirtyR46.original_split_thirty
feit_report_type Feit.E6UnipotentSplitOriginalActorR46.OriginalData.finish
feit_report_type Feit.E6UnipotentSplitHCOriginalR46.original_nontoral_matched
feit_report_type Feit.E6UnipotentSplitHCOriginalR46.original_toral_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6UnipotentSplitOriginalActorR46, `Feit.E6UnipotentSplitHCOriginalR46, `Feit.E6UnipotentSplitThirtyR46] do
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
