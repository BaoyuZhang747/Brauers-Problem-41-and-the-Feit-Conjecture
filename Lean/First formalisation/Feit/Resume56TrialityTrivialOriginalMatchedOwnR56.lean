import Feit.AxiomGate
import Feit.TrialityTrivialOriginalMatchedR56

/-! First new-only audit of the three literal-source original principal matched conclusions.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityTrivialOriginalMatchedR56.exists_original_principal_matched,
      `Feit.TrialityTrivialOriginalMatchedR56.original_odd_principal,
      `Feit.TrialityTrivialOriginalMatchedR56.original_even_principal] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityTrivialOriginalMatchedR56
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialOriginalMatchedR56.exists_original_principal_matched
feit_report_type Feit.TrialityTrivialOriginalMatchedR56.exists_original_principal_matched
#print Feit.TrialityTrivialOriginalMatchedR56.exists_original_principal_matched

feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialOriginalMatchedR56.original_odd_principal
feit_report_type Feit.TrialityTrivialOriginalMatchedR56.original_odd_principal
#print Feit.TrialityTrivialOriginalMatchedR56.original_odd_principal

feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialOriginalMatchedR56.original_even_principal
feit_report_type Feit.TrialityTrivialOriginalMatchedR56.original_even_principal
#print Feit.TrialityTrivialOriginalMatchedR56.original_even_principal

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityTrivialOriginalMatchedR56] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Complete-inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Complete-inventory value contains a placeholder: {declaration}"

