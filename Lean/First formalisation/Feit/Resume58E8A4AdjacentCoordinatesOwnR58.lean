import Feit.AxiomGate
import Feit.E8A4AdjacentCoordinatesR58

/-! First new-only audit of the literal original adjacent pairings and positive-turn labels.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8A4AdjacentCoordinatesR58.integralAdjacent,
      `Feit.E8A4AdjacentCoordinatesR58.cartanEntry,
      `Feit.E8A4AdjacentCoordinatesR58.labelTurn,
      `Feit.E8A4AdjacentCoordinatesR58.integral_adjacent_pairing,
      `Feit.E8A4AdjacentCoordinatesR58.positive_lift_power_root] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4AdjacentCoordinatesR58
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4AdjacentCoordinatesR58.integral_adjacent_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4AdjacentCoordinatesR58.positive_lift_power_root
feit_report_type Feit.E8A4AdjacentCoordinatesR58.integralAdjacent
feit_report_type Feit.E8A4AdjacentCoordinatesR58.cartanEntry
feit_report_type Feit.E8A4AdjacentCoordinatesR58.labelTurn
feit_report_type Feit.E8A4AdjacentCoordinatesR58.integral_adjacent_pairing
feit_report_type Feit.E8A4AdjacentCoordinatesR58.positive_lift_power_root
#print Feit.E8A4AdjacentCoordinatesR58.integralAdjacent
#print Feit.E8A4AdjacentCoordinatesR58.cartanEntry
#print Feit.E8A4AdjacentCoordinatesR58.labelTurn
#print Feit.E8A4AdjacentCoordinatesR58.integral_adjacent_pairing
#print Feit.E8A4AdjacentCoordinatesR58.positive_lift_power_root

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
        `Feit.E8A4AdjacentCoordinatesR58.integralAdjacent,
        `Feit.E8A4AdjacentCoordinatesR58.cartanEntry,
        `Feit.E8A4AdjacentCoordinatesR58.labelTurn,
        `Feit.E8A4AdjacentCoordinatesR58.integral_adjacent_pairing,
        `Feit.E8A4AdjacentCoordinatesR58.positive_lift_power_root] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4AdjacentCoordinatesR58] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

