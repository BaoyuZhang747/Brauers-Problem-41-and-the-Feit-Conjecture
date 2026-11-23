import Feit.AxiomGate
import Feit.E8OriginalToralSourceR49
import Feit.E8ToralOriginalHCSourceR49
import Feit.E8OriginalToralCasesR49
import Feit.E8OriginalToralParityR49
import Feit.E8ToralOriginalHCSimplyLacedR49

/-! Only the five new original toral source/HC/case/parity modules. Thirteen selected
serialized values, four source/constructor types, five module gates and
inventories, seven limited direct-premise controls, seven bounded type reports
and the two source definitions. No old HC, coefficient or actor proof replay.
The actual dual torus/normalizer and centralizer simple-root dictionary remain
precise source inputs; these checks do not inhabit them. Printed reports may
elide terms. No whole split-prime or universal source-applicability claim. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E8OriginalToralSourceR49.stabilizer,
    `Feit.E8OriginalToralSourceR49.original_stabilizer_eq,
    `Feit.E8OriginalToralSourceR49.originalCentralizerEquiv,
    `Feit.E8OriginalToralSourceR49.originalCentralizerEquiv_val,
    `Feit.E8OriginalToralSourceR49.original_field_invariant,
    `Feit.E8OriginalToralSourceR49.original_no_exceptional_components,
    `Feit.E8ToralOriginalHCSourceR49.original_toral_hc_full_actor,
    `Feit.E8OriginalToralCasesR49.original_toral_component_cases,
    `Feit.E8OriginalToralCasesR49.original_toral_no_e8,
    `Feit.E8OriginalToralCasesR49.original_toral_coxeter_cases,
    `Feit.E8OriginalToralParityR49.simply_laced_parameter_parity,
    `Feit.E8OriginalToralParityR49.original_toral_parameter_parity,
    `Feit.E8ToralOriginalHCSimplyLacedR49.original_toral_hc_simply_laced_full_actor] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
  for declaration in #[`Feit.E8OriginalToralSourceR49.Source,
      `Feit.E8OriginalToralSourceR49.Source.mk,
      `Feit.E8OriginalToralSourceR49.CentralizerCoxeterDictionary,
      `Feit.E8OriginalToralSourceR49.CentralizerCoxeterDictionary.mk] do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source type contains a placeholder: {declaration}"
    logInfo m!"FEIT_SELECTED_TYPE_CLEAN {declaration}"

feit_assert_module_axioms Feit.E8OriginalToralSourceR49
feit_assert_module_axioms Feit.E8ToralOriginalHCSourceR49
feit_assert_module_axioms Feit.E8OriginalToralCasesR49
feit_assert_module_axioms Feit.E8OriginalToralParityR49
feit_assert_module_axioms Feit.E8ToralOriginalHCSimplyLacedR49
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalToralSourceR49.original_stabilizer_eq
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalToralSourceR49.original_field_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalToralSourceR49.original_no_exceptional_components
feit_assert_no_direct_conclusion_hypothesis Feit.E8ToralOriginalHCSourceR49.original_toral_hc_full_actor
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalToralCasesR49.original_toral_coxeter_cases
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalToralParityR49.original_toral_parameter_parity
feit_assert_no_direct_conclusion_hypothesis Feit.E8ToralOriginalHCSimplyLacedR49.original_toral_hc_simply_laced_full_actor
feit_report_type Feit.E8OriginalToralParityR49.original_toral_parameter_parity
feit_report_type Feit.E8ToralOriginalHCSimplyLacedR49.original_toral_hc_simply_laced_full_actor
feit_report_type Feit.E8OriginalToralCasesR49.original_toral_coxeter_cases
feit_report_type Feit.E8OriginalToralSourceR49.original_stabilizer_eq
feit_report_type Feit.E8OriginalToralSourceR49.original_field_invariant
feit_report_type Feit.E8OriginalToralSourceR49.original_no_exceptional_components
feit_report_type Feit.E8ToralOriginalHCSourceR49.original_toral_hc_full_actor
#print Feit.E8OriginalToralSourceR49.Source
#print Feit.E8OriginalToralSourceR49.CentralizerCoxeterDictionary

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8OriginalToralSourceR49,
      `Feit.E8ToralOriginalHCSourceR49,
      `Feit.E8OriginalToralCasesR49,
      `Feit.E8OriginalToralParityR49,
      `Feit.E8ToralOriginalHCSimplyLacedR49] do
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
