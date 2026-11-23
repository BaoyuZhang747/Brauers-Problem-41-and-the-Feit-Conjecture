import Feit.AxiomGate
import Feit.E7MixedOriginalNormalCoordinatesR49

/-! New-only original S/normal character and action-coordinate audit.
Exact stored values are checked; bounded printed elisions are not extra
proof credit. No earlier character/action/cover proof replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalNormalEquiv,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalNormalEquiv_val,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalNormalCharacter,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalNormalCharacter_apply,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalNormalCharacter_field,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalNormalCharacter_degree,
      `Feit.E7MixedOriginalNormalCoordinatesR49.original_normal_matrix_trace,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalAction,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalImage,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalAction_inl_coordinate,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalAction_diagonal,
      `Feit.E7MixedOriginalNormalCoordinatesR49.originalAction_field,
      `Feit.E7MixedOriginalNormalCoordinatesR49.transported_original_action_image,
      `Feit.E7MixedOriginalNormalCoordinatesR49.transported_cover_action_image] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalNormalCoordinatesR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalCoordinatesR49.originalNormalCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalCoordinatesR49.original_normal_matrix_trace
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalCoordinatesR49.originalAction_diagonal
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalCoordinatesR49.originalAction_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalCoordinatesR49.transported_original_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalCoordinatesR49.transported_cover_action_image
feit_report_type Feit.E7MixedOriginalNormalCoordinatesR49.originalNormalEquiv
feit_report_type Feit.E7MixedOriginalNormalCoordinatesR49.originalNormalCharacter
feit_report_type Feit.E7MixedOriginalNormalCoordinatesR49.original_normal_matrix_trace
feit_report_type Feit.E7MixedOriginalNormalCoordinatesR49.originalAction
feit_report_type Feit.E7MixedOriginalNormalCoordinatesR49.originalAction_diagonal
feit_report_type Feit.E7MixedOriginalNormalCoordinatesR49.originalAction_field
feit_report_type Feit.E7MixedOriginalNormalCoordinatesR49.transported_cover_action_image
#print Feit.E7MixedOriginalNormalCoordinatesR49.original_normal_matrix_trace
#print Feit.E7MixedOriginalNormalCoordinatesR49.transported_cover_action_image

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalNormalCoordinatesR49] do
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
