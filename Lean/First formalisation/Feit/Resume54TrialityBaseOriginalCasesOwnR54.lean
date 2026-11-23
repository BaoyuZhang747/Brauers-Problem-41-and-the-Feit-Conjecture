import Feit.AxiomGate
import Feit.TrialityBaseOriginalCasesR54
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  let declaration := `Feit.TrialityBaseOriginalCasesR54.full_stabilizer
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value"
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
    throwError "Selected expression contains placeholder"
feit_assert_module_axioms Feit.TrialityBaseOriginalCasesR54
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityBaseOriginalCasesR54.full_stabilizer
feit_report_type Feit.TrialityBaseOriginalCasesR54.full_stabilizer
#print Feit.TrialityBaseOriginalCasesR54.full_stabilizer
feit_report_type Feit.TrialityBaseOriginalCasesR54.RawCase.unipotentOdd
feit_report_type Feit.TrialityBaseOriginalCasesR54.RawCase.unipotentTwo
feit_report_type Feit.TrialityBaseOriginalCasesR54.RawCase.isolated
feit_report_type Feit.TrialityBaseOriginalCasesR54.RawCase.a2Odd
run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityBaseOriginalCasesR54
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing module data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Placeholder in type {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Placeholder in value {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
