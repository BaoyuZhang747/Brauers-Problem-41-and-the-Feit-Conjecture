import Feit.AxiomGate
import Feit.E8CubicOriginalInertiaResidualR51

/-! First audit of the original same-X inertia/residual joins only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8CubicOriginalInertiaResidualR51.original_return_cube_of_inertia,
    `Feit.E8CubicOriginalInertiaResidualR51.original_return_fixed_of_actual_multiplicity,
    `Feit.E8CubicOriginalInertiaResidualR51.original_residual_trivial_of_fixed_return] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalInertiaResidualR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalInertiaResidualR51.original_return_cube_of_inertia
feit_report_type Feit.E8CubicOriginalInertiaResidualR51.original_return_cube_of_inertia
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalInertiaResidualR51.original_return_fixed_of_actual_multiplicity
feit_report_type Feit.E8CubicOriginalInertiaResidualR51.original_return_fixed_of_actual_multiplicity
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalInertiaResidualR51.original_residual_trivial_of_fixed_return
feit_report_type Feit.E8CubicOriginalInertiaResidualR51.original_residual_trivial_of_fixed_return

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalInertiaResidualR51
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
