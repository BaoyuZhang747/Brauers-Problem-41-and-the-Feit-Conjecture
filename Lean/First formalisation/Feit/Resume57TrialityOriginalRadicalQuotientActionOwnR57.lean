import Feit.AxiomGate
import Feit.TrialityOriginalRadicalQuotientActionR57

/-! First focused audit of the original lower action and its descent on the same homogeneous quotient. Two data definitions and two theorem exports are read individually; direct-conclusion controls apply only to the theorems. All private helpers and local instances remain in the unfiltered stored-expression inventory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalRadicalQuotientActionR57.lowerAmbient,
      `Feit.TrialityOriginalRadicalQuotientActionR57.lowerAmbient_normalizes,
      `Feit.TrialityOriginalRadicalQuotientActionR57.quotientAction,
      `Feit.TrialityOriginalRadicalQuotientActionR57.quotientAction_square] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalRadicalQuotientActionR57
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRadicalQuotientActionR57.lowerAmbient_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRadicalQuotientActionR57.quotientAction_square

feit_report_type Feit.TrialityOriginalRadicalQuotientActionR57.lowerAmbient
#print Feit.TrialityOriginalRadicalQuotientActionR57.lowerAmbient
feit_report_type Feit.TrialityOriginalRadicalQuotientActionR57.lowerAmbient_normalizes
#print Feit.TrialityOriginalRadicalQuotientActionR57.lowerAmbient_normalizes
feit_report_type Feit.TrialityOriginalRadicalQuotientActionR57.quotientAction
#print Feit.TrialityOriginalRadicalQuotientActionR57.quotientAction
feit_report_type Feit.TrialityOriginalRadicalQuotientActionR57.quotientAction_square
#print Feit.TrialityOriginalRadicalQuotientActionR57.quotientAction_square

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalRadicalQuotientActionR57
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
