import Feit.AxiomGate
import Feit.E7A1D6OriginalWallCoordinatesR58

/-! Focused first-own: same original Cartan reflections and D4/D5 words. Actual root/base/longest interpretation remains explicit. New declarations only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7A1D6OriginalWallCoordinatesR58.simpleReflection, `Feit.E7A1D6OriginalWallCoordinatesR58.simpleReflection_formula, `Feit.E7A1D6OriginalWallCoordinatesR58.d4Word, `Feit.E7A1D6OriginalWallCoordinatesR58.d5Word, `Feit.E7A1D6OriginalWallCoordinatesR58.d4Word_simple, `Feit.E7A1D6OriginalWallCoordinatesR58.d5Word_simple, `Feit.E7A1D6OriginalWallCoordinatesR58.thetaReflection, `Feit.E7A1D6OriginalWallCoordinatesR58.thetaReflection_formula, `Feit.E7A1D6OriginalWallCoordinatesR58.theta_pairing, `Feit.E7A1D6OriginalWallCoordinatesR58.wallWord, `Feit.E7A1D6OriginalWallCoordinatesR58.wallWord_quotient] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A1D6OriginalWallCoordinatesR58
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalWallCoordinatesR58.simpleReflection_formula
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalWallCoordinatesR58.d4Word_simple
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalWallCoordinatesR58.d5Word_simple
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalWallCoordinatesR58.thetaReflection_formula
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalWallCoordinatesR58.theta_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalWallCoordinatesR58.wallWord_quotient

feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.simpleReflection
#print Feit.E7A1D6OriginalWallCoordinatesR58.simpleReflection
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.simpleReflection_formula
#print Feit.E7A1D6OriginalWallCoordinatesR58.simpleReflection_formula
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.d4Word
#print Feit.E7A1D6OriginalWallCoordinatesR58.d4Word
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.d5Word
#print Feit.E7A1D6OriginalWallCoordinatesR58.d5Word
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.d4Word_simple
#print Feit.E7A1D6OriginalWallCoordinatesR58.d4Word_simple
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.d5Word_simple
#print Feit.E7A1D6OriginalWallCoordinatesR58.d5Word_simple
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.thetaReflection
#print Feit.E7A1D6OriginalWallCoordinatesR58.thetaReflection
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.thetaReflection_formula
#print Feit.E7A1D6OriginalWallCoordinatesR58.thetaReflection_formula
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.theta_pairing
#print Feit.E7A1D6OriginalWallCoordinatesR58.theta_pairing
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.wallWord
#print Feit.E7A1D6OriginalWallCoordinatesR58.wallWord
feit_report_type Feit.E7A1D6OriginalWallCoordinatesR58.wallWord_quotient
#print Feit.E7A1D6OriginalWallCoordinatesR58.wallWord_quotient

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A1D6OriginalWallCoordinatesR58] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains a placeholder: {declaration}"
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
