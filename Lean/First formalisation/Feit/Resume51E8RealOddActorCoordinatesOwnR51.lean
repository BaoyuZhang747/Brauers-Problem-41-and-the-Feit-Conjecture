import Feit.AxiomGate
import Feit.E8RealOddOriginalActorCoordinatesR50

/-! First focused audit of the new literal actor coordinates, derived action squares, given-E0 image and lower carrier word. Existing parents are reused without re-audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
run_cmd do
  for declaration in #[`Feit.E8RealOddOriginalActorCoordinatesR50.normalEquiv,
    `Feit.E8RealOddOriginalActorCoordinatesR50.normalEquiv_value,
    `Feit.E8RealOddOriginalActorCoordinatesR50.original_normal_action,
    `Feit.E8RealOddOriginalActorCoordinatesR50.original_action_image,
    `Feit.E8RealOddOriginalActorCoordinatesR50.original_centralizer,
    `Feit.E8RealOddOriginalActorCoordinatesR50.lowerEquiv,
    `Feit.E8RealOddOriginalActorCoordinatesR50.lowerEquiv_value,
    `Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_normal_square,
    `Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_action,
    `Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_word,
    `Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_action_word] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalActorCoordinatesR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCoordinatesR50.normalEquiv_value
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCoordinatesR50.original_normal_action
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCoordinatesR50.original_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCoordinatesR50.original_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCoordinatesR50.lowerEquiv_value
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_normal_square
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_action
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_word
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_action_word
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.actor
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.normal
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.lower
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.normalEquiv
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.normalEquiv_value
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.original_normal_action
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.original_action_image
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.original_centralizer
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.lowerEquiv
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.lowerEquiv_value
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_normal_square
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_action
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_word
feit_report_type Feit.E8RealOddOriginalActorCoordinatesR50.original_lower_action_word

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8RealOddOriginalActorCoordinatesR50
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
