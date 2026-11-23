import Feit.AxiomGate
import Feit.TrialityOriginalGeometricActionR57

/-! First focused audit of the same corrected packet action. Three data definitions and four theorem exports are read individually. Four direct-conclusion controls apply only to the theorems; private helpers and local instances remain in the complete stored-expression inventory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalGeometricActionR57.correctedEnd,
      `Feit.TrialityOriginalGeometricActionR57.actor,
      `Feit.TrialityOriginalGeometricActionR57.point,
      `Feit.TrialityOriginalGeometricActionR57.actor_generator,
      `Feit.TrialityOriginalGeometricActionR57.point_covariance,
      `Feit.TrialityOriginalGeometricActionR57.point_fixed,
      `Feit.TrialityOriginalGeometricActionR57.actor_commutes] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalGeometricActionR57
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalGeometricActionR57.actor_generator
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalGeometricActionR57.point_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalGeometricActionR57.point_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalGeometricActionR57.actor_commutes

feit_report_type Feit.TrialityOriginalGeometricActionR57.correctedEnd
#print Feit.TrialityOriginalGeometricActionR57.correctedEnd
feit_report_type Feit.TrialityOriginalGeometricActionR57.actor
#print Feit.TrialityOriginalGeometricActionR57.actor
feit_report_type Feit.TrialityOriginalGeometricActionR57.point
#print Feit.TrialityOriginalGeometricActionR57.point
feit_report_type Feit.TrialityOriginalGeometricActionR57.actor_generator
#print Feit.TrialityOriginalGeometricActionR57.actor_generator
feit_report_type Feit.TrialityOriginalGeometricActionR57.point_covariance
#print Feit.TrialityOriginalGeometricActionR57.point_covariance
feit_report_type Feit.TrialityOriginalGeometricActionR57.point_fixed
#print Feit.TrialityOriginalGeometricActionR57.point_fixed
feit_report_type Feit.TrialityOriginalGeometricActionR57.actor_commutes
#print Feit.TrialityOriginalGeometricActionR57.actor_commutes

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalGeometricActionR57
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
