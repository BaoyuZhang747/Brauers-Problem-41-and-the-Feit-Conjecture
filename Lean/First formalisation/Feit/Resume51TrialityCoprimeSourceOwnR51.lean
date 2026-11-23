import Feit.AxiomGate
import Feit.TrialityOriginalCoprimeSourceR50
import Feit.TrialityOriginalCoprimeOpaqueSourceR51

/-! First source and opaque-constructor audit. Eleven stored values, including
the opaque implementation value, two strict module gates/full inventories,
six necessary direct-conclusion controls and seven bounded type reports.
Both source and opaque helper are actual. Original caller audits are deferred
to their own first actual-parent check; none of their failed jobs is credited.
This first audit replaces the unadmitted R50 combined source/caller draft.
No passed audit is repeated, and original geometry/source holds remain. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalCoprimeSourceR50.originalLabel,
      `Feit.TrialityOriginalCoprimeSourceR50.coprimeSeries,
      `Feit.TrialityOriginalCoprimeSourceR50.originalPoint,
      `Feit.TrialityOriginalCoprimeSourceR50.ordinary,
      `Feit.TrialityOriginalCoprimeSourceR50.original_selected_label,
      `Feit.TrialityOriginalCoprimeSourceR50.original_selected_series,
      `Feit.TrialityOriginalCoprimeSourceR50.original_upper_value,
      `Feit.TrialityOriginalCoprimeSourceR50.original_selected_ordinary,
      `Feit.TrialityOriginalCoprimeSourceR50.original_lower_invariant,
      `Feit.TrialityOriginalCoprimeSourceR50.originalSource,
      `Feit.TrialityOriginalCoprimeOpaqueSourceR51.originalSource] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalCoprimeSourceR50
feit_assert_module_axioms Feit.TrialityOriginalCoprimeOpaqueSourceR51
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCoprimeSourceR50.original_selected_label
feit_report_type Feit.TrialityOriginalCoprimeSourceR50.original_selected_label
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCoprimeSourceR50.original_selected_series
feit_report_type Feit.TrialityOriginalCoprimeSourceR50.original_selected_series
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCoprimeSourceR50.original_upper_value
feit_report_type Feit.TrialityOriginalCoprimeSourceR50.original_upper_value
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCoprimeSourceR50.original_selected_ordinary
feit_report_type Feit.TrialityOriginalCoprimeSourceR50.original_selected_ordinary
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCoprimeSourceR50.original_lower_invariant
feit_report_type Feit.TrialityOriginalCoprimeSourceR50.original_lower_invariant
feit_report_type Feit.TrialityOriginalCoprimeSourceR50.originalSource
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCoprimeOpaqueSourceR51.originalSource
feit_report_type Feit.TrialityOriginalCoprimeOpaqueSourceR51.originalSource

#print Feit.TrialityOriginalCoprimeSourceR50.originalLabel
#print Feit.TrialityOriginalCoprimeSourceR50.originalSource
#print Feit.TrialityOriginalCoprimeOpaqueSourceR51.originalSource

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalCoprimeSourceR50, `Feit.TrialityOriginalCoprimeOpaqueSourceR51] do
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
