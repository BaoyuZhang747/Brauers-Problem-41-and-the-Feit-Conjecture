import Feit.AxiomGate
import Feit.TrialityOriginalCoprimeOrdinaryR58

/-! Six exact stored coordinate/application exports. Three theorem controls; complete unfiltered module inventory includes all local finite instances. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv,
      `Feit.TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv_apply,
      `Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv,
      `Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv_label,
      `Feit.TrialityOriginalCoprimeOrdinaryR58.originalVarying,
      `Feit.TrialityOriginalCoprimeOrdinaryR58.ordinary_on_original_coprime] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalCoprimeOrdinaryR58
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv_label
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalCoprimeOrdinaryR58.ordinary_on_original_coprime
feit_report_type Feit.TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv
#print Feit.TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv
feit_report_type Feit.TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv_apply
#print Feit.TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv_apply
feit_report_type Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
#print Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
feit_report_type Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv_label
#print Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv_label
feit_report_type Feit.TrialityOriginalCoprimeOrdinaryR58.originalVarying
#print Feit.TrialityOriginalCoprimeOrdinaryR58.originalVarying
feit_report_type Feit.TrialityOriginalCoprimeOrdinaryR58.ordinary_on_original_coprime
#print Feit.TrialityOriginalCoprimeOrdinaryR58.ordinary_on_original_coprime

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalCoprimeOrdinaryR58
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
