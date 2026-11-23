import Feit.AxiomGate
import Feit.OddD4DisconnectedOriginalCoordinatesR52

/-! First new-only strict audit of the seven original disconnected-D4 coordinate deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddD4DisconnectedOriginalCoordinatesR52.involutions_commute,
      `Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_lattice_shifts,
      `Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_fixed_mod_lattice,
      `Feit.OddD4DisconnectedOriginalCoordinatesR52.common_fixed_line,
      `Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_root_bounds,
      `Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_roots_not_integral,
      `Feit.OddD4DisconnectedOriginalCoordinatesR52.line_zero_roots] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddD4DisconnectedOriginalCoordinatesR52
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.k
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.g
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.line
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.AdjointLattice
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4DisconnectedOriginalCoordinatesR52.involutions_commute
feit_report_type Feit.OddD4DisconnectedOriginalCoordinatesR52.involutions_commute
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.involutions_commute
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_lattice_shifts
feit_report_type Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_lattice_shifts
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_lattice_shifts
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_fixed_mod_lattice
feit_report_type Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_fixed_mod_lattice
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_fixed_mod_lattice
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4DisconnectedOriginalCoordinatesR52.common_fixed_line
feit_report_type Feit.OddD4DisconnectedOriginalCoordinatesR52.common_fixed_line
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.common_fixed_line
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_root_bounds
feit_report_type Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_root_bounds
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_root_bounds
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_roots_not_integral
feit_report_type Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_roots_not_integral
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.parameter_roots_not_integral
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4DisconnectedOriginalCoordinatesR52.line_zero_roots
feit_report_type Feit.OddD4DisconnectedOriginalCoordinatesR52.line_zero_roots
#print Feit.OddD4DisconnectedOriginalCoordinatesR52.line_zero_roots

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddD4DisconnectedOriginalCoordinatesR52] do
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
