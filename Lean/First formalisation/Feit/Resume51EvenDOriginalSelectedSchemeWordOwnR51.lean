import Feit.AxiomGate
import Feit.EvenDOriginalSelectedSchemeWordR50

/-! First new-only audit of the same selected graph/field scheme word.
One stored theorem, one module gate/full inventory, one limited direct
conclusion control and bounded type report. Earlier finite word and scheme
root audits are reused. Exact scheme-word parent must actually pass first;
actual graph/field/source applications and strict even-D whole hold remain. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalSelectedSchemeWordR50.original_selected_scheme_word] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalSelectedSchemeWordR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSelectedSchemeWordR50.original_selected_scheme_word
feit_report_type Feit.EvenDOriginalSelectedSchemeWordR50.original_selected_scheme_word

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalSelectedSchemeWordR50] do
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
