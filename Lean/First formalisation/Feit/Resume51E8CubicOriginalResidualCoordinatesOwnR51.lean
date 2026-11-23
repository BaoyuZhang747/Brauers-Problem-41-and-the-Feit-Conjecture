import Feit.AxiomGate
import Feit.E8CubicOriginalResidueCharacterR51
import Feit.E8CubicOriginalResidualCoordinatesR51

/-! First new-only same residual coordinates audit; both exact actual parents required. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 5000

run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalResidueCharacterR51.original_support_divides,
    `Feit.E8CubicOriginalResidueCharacterR51.originalResidueCharacter,
    `Feit.E8CubicOriginalResidueCharacterR51.originalResidueCharacter_cube,
    `Feit.E8CubicOriginalResidueCharacterR51.original_finite_residue_factorization,
    `Feit.E8CubicOriginalResidualCoordinatesR51.exists_original_residual_coordinates] do
    let info ← getConstInfo declaration
    let some value ← pure (info.value? (allowOpaque := true))
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected expression contains placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalResidueCharacterR51
feit_assert_module_axioms Feit.E8CubicOriginalResidualCoordinatesR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalResidueCharacterR51.original_support_divides
feit_report_type Feit.E8CubicOriginalResidueCharacterR51.original_support_divides
feit_report_type Feit.E8CubicOriginalResidueCharacterR51.originalResidueCharacter
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalResidueCharacterR51.originalResidueCharacter_cube
feit_report_type Feit.E8CubicOriginalResidueCharacterR51.originalResidueCharacter_cube
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalResidueCharacterR51.original_finite_residue_factorization
feit_report_type Feit.E8CubicOriginalResidueCharacterR51.original_finite_residue_factorization
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalResidualCoordinatesR51.exists_original_residual_coordinates
feit_report_type Feit.E8CubicOriginalResidualCoordinatesR51.exists_original_residual_coordinates

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8CubicOriginalResidueCharacterR51, `Feit.E8CubicOriginalResidualCoordinatesR51] do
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
