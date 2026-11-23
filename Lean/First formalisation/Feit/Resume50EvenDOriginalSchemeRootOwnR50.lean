import Feit.AxiomGate
import Feit.EvenDOriginalSchemeRootR50

/-! First new-only audit of the original same-norm to scheme-power adapter.
Two stored theorem values, limited premise controls and bounded types;
one module gate and complete inventory. Exact mathematical parent must pass
first. The norm is the prior native CharacterRoot output, while the actual
scheme base return and point square remain original source applications.
No old norm, CharacterRoot or operator audit is replayed; whole hold stays. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalSchemeRootR50.orderedNorm_eq_twistedProduct,
    `Feit.EvenDOriginalSchemeRootR50.original_corrected_scheme_root] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalSchemeRootR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSchemeRootR50.orderedNorm_eq_twistedProduct
feit_report_type Feit.EvenDOriginalSchemeRootR50.orderedNorm_eq_twistedProduct
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSchemeRootR50.original_corrected_scheme_root
feit_report_type Feit.EvenDOriginalSchemeRootR50.original_corrected_scheme_root

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalSchemeRootR50] do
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
