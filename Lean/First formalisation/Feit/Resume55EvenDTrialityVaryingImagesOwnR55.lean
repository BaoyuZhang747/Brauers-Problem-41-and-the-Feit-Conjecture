import Feit.AxiomGate
import Feit.EvenDTrialityVaryingImagesR55

/-! First new-only raw-case application audit. Retained endpoints are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDTrialityVaryingImagesR55.image,
      `Feit.EvenDTrialityVaryingImagesR55.image_zero,
      `Feit.EvenDTrialityVaryingImagesR55.transition_kernel,
      `Feit.EvenDTrialityVaryingImagesR55.transition,
      `Feit.EvenDTrialityVaryingImagesR55.transition_square,
      `Feit.EvenDTrialityVaryingImagesR55.target_square,
      `Feit.EvenDTrialityVaryingImagesR55.normalizer,
      `Feit.EvenDTrialityVaryingImagesR55.normalizes,
      `Feit.EvenDTrialityVaryingImagesR55.target_normalizes_fixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDTrialityVaryingImagesR55
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingImagesR55.image
feit_report_type Feit.EvenDTrialityVaryingImagesR55.image
#print Feit.EvenDTrialityVaryingImagesR55.image
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingImagesR55.image_zero
feit_report_type Feit.EvenDTrialityVaryingImagesR55.image_zero
#print Feit.EvenDTrialityVaryingImagesR55.image_zero
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingImagesR55.transition_kernel
feit_report_type Feit.EvenDTrialityVaryingImagesR55.transition_kernel
#print Feit.EvenDTrialityVaryingImagesR55.transition_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingImagesR55.transition
feit_report_type Feit.EvenDTrialityVaryingImagesR55.transition
#print Feit.EvenDTrialityVaryingImagesR55.transition
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingImagesR55.transition_square
feit_report_type Feit.EvenDTrialityVaryingImagesR55.transition_square
#print Feit.EvenDTrialityVaryingImagesR55.transition_square
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingImagesR55.target_square
feit_report_type Feit.EvenDTrialityVaryingImagesR55.target_square
#print Feit.EvenDTrialityVaryingImagesR55.target_square
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingImagesR55.normalizer
feit_report_type Feit.EvenDTrialityVaryingImagesR55.normalizer
#print Feit.EvenDTrialityVaryingImagesR55.normalizer
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingImagesR55.normalizes
feit_report_type Feit.EvenDTrialityVaryingImagesR55.normalizes
#print Feit.EvenDTrialityVaryingImagesR55.normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingImagesR55.target_normalizes_fixed
feit_report_type Feit.EvenDTrialityVaryingImagesR55.target_normalizes_fixed
#print Feit.EvenDTrialityVaryingImagesR55.target_normalizes_fixed

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDTrialityVaryingImagesR55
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

feit_report_type Feit.EvenDTrialityVaryingImagesR55.Data.mk
