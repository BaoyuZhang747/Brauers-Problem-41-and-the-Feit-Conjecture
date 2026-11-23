import Feit.AxiomGate
import Feit.E7D4OriginalRootCoordinatesR51

/-! First audit of only the new D4 coordinate module. The retained
node-four matrix module and its audit are reused without replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7D4OriginalRootCoordinatesR51.w,
    `Feit.E7D4OriginalRootCoordinatesR51.omega1,
    `Feit.E7D4OriginalRootCoordinatesR51.omega6,
    `Feit.E7D4OriginalRootCoordinatesR51.parameter,
    `Feit.E7D4OriginalRootCoordinatesR51.toral,
    `Feit.E7D4OriginalRootCoordinatesR51.original_involution,
    `Feit.E7D4OriginalRootCoordinatesR51.original_isometry,
    `Feit.E7D4OriginalRootCoordinatesR51.original_extended_roots,
    `Feit.E7D4OriginalRootCoordinatesR51.original_fundamental_pairings,
    `Feit.E7D4OriginalRootCoordinatesR51.original_toral_coordinates,
    `Feit.E7D4OriginalRootCoordinatesR51.original_parameter_pairings,
    `Feit.E7D4OriginalRootCoordinatesR51.original_w_toral,
    `Feit.E7D4OriginalRootCoordinatesR51.original_w_parameter,
    `Feit.E7D4OriginalRootCoordinatesR51.original_kernel_coordinates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7D4OriginalRootCoordinatesR51
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalRootCoordinatesR51.original_involution
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalRootCoordinatesR51.original_isometry
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalRootCoordinatesR51.original_extended_roots
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalRootCoordinatesR51.original_fundamental_pairings
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalRootCoordinatesR51.original_toral_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalRootCoordinatesR51.original_parameter_pairings
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalRootCoordinatesR51.original_w_toral
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalRootCoordinatesR51.original_w_parameter
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalRootCoordinatesR51.original_kernel_coordinates
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.w
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.omega1
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.omega6
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.parameter
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.toral
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.original_involution
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.original_isometry
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.original_extended_roots
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.original_fundamental_pairings
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.original_toral_coordinates
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.original_parameter_pairings
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.original_w_toral
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.original_w_parameter
feit_report_type Feit.E7D4OriginalRootCoordinatesR51.original_kernel_coordinates

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E7D4OriginalRootCoordinatesR51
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
