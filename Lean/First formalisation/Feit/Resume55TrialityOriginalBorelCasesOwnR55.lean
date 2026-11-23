import Feit.AxiomGate
import Feit.TrialityOriginalBorelCasesR55

/-! First new-only audit of the canonical root and literal Borel occurrence attachment.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalBorelCasesR55.unipotent_matched,
      `Feit.TrialityOriginalBorelCasesR55.full_stabilizer,
      `Feit.TrialityOriginalBorelCasesR55.ordinary_full,
      `Feit.TrialityOriginalBorelCasesR55.source_condition,
      `Feit.TrialityOriginalBorelCasesR55.has_source] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalBorelCasesR55
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalBorelCasesR55.unipotent_matched
feit_report_type Feit.TrialityOriginalBorelCasesR55.unipotent_matched
#print Feit.TrialityOriginalBorelCasesR55.unipotent_matched
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalBorelCasesR55.full_stabilizer
feit_report_type Feit.TrialityOriginalBorelCasesR55.full_stabilizer
#print Feit.TrialityOriginalBorelCasesR55.full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalBorelCasesR55.ordinary_full
feit_report_type Feit.TrialityOriginalBorelCasesR55.ordinary_full
#print Feit.TrialityOriginalBorelCasesR55.ordinary_full
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalBorelCasesR55.source_condition
feit_report_type Feit.TrialityOriginalBorelCasesR55.source_condition
#print Feit.TrialityOriginalBorelCasesR55.source_condition
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalBorelCasesR55.has_source
feit_report_type Feit.TrialityOriginalBorelCasesR55.has_source
#print Feit.TrialityOriginalBorelCasesR55.has_source

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalBorelCasesR55] do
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

