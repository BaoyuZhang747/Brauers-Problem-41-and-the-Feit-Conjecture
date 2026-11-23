import Feit.AxiomGate
import Feit.EvenDTrialityA1CubedImageSourceR55

/-! First new-only raw-case application audit. Retained endpoints are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDTrialityA1CubedImageSourceR55.chosenImage,
      `Feit.EvenDTrialityA1CubedImageSourceR55.ImageFactor.kernel,
      `Feit.EvenDTrialityA1CubedImageSourceR55.Input.toInput,
      `Feit.EvenDTrialityA1CubedImageSourceR55.prescribed_cover_clause] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDTrialityA1CubedImageSourceR55
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1CubedImageSourceR55.chosenImage
feit_report_type Feit.EvenDTrialityA1CubedImageSourceR55.chosenImage
#print Feit.EvenDTrialityA1CubedImageSourceR55.chosenImage
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1CubedImageSourceR55.ImageFactor.kernel
feit_report_type Feit.EvenDTrialityA1CubedImageSourceR55.ImageFactor.kernel
#print Feit.EvenDTrialityA1CubedImageSourceR55.ImageFactor.kernel
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1CubedImageSourceR55.Input.toInput
feit_report_type Feit.EvenDTrialityA1CubedImageSourceR55.Input.toInput
#print Feit.EvenDTrialityA1CubedImageSourceR55.Input.toInput
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA1CubedImageSourceR55.prescribed_cover_clause
feit_report_type Feit.EvenDTrialityA1CubedImageSourceR55.prescribed_cover_clause
#print Feit.EvenDTrialityA1CubedImageSourceR55.prescribed_cover_clause

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDTrialityA1CubedImageSourceR55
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

feit_report_type Feit.EvenDTrialityA1CubedImageSourceR55.ImageFactor.mk
feit_report_type Feit.EvenDTrialityA1CubedImageSourceR55.AffineImageStatement
