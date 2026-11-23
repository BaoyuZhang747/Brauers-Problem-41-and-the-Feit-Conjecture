import Feit.AxiomGate
import Feit.E7MixedOriginalLangWitnessR50

/-! Focused audit of the new same-E6 witness bridge. The registered Lang
statement and the actual finite-model/positive-inclusion data remain explicit
inputs. The limited direct-hypothesis check is not a source-applicability proof. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalLangWitnessR50.same_positive_iterate,
      `Feit.E7MixedOriginalLangWitnessR50.exists_in_original_subgroup,
      `Feit.E7MixedOriginalLangWitnessR50.exists_for_original_c] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalLangWitnessR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangWitnessR50.same_positive_iterate
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangWitnessR50.exists_in_original_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangWitnessR50.exists_for_original_c
feit_report_type Feit.E7MixedOriginalLangWitnessR50.same_positive_iterate
feit_report_type Feit.E7MixedOriginalLangWitnessR50.exists_in_original_subgroup
feit_report_type Feit.E7MixedOriginalLangWitnessR50.exists_for_original_c

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E7MixedOriginalLangWitnessR50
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
