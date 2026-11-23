import Feit.AxiomGate
import Feit.E6ZeroOuterCoordinatePeriodsR55

/-! First new-only audit of ZERO actual outer coordinates for the SAME semidirect ambient and lift; quotient facts only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroOuterCoordinatePeriodsR55.outerQuotient_value,
      `Feit.E6ZeroOuterCoordinatePeriodsR55.cyclic_period,
      `Feit.E6ZeroOuterCoordinatePeriodsR55.cyclic_generates,
      `Feit.E6ZeroOuterCoordinatePeriodsR55.split_graph_cover,
      `Feit.E6ZeroOuterCoordinatePeriodsR55.split_periods,
      `Feit.E6ZeroOuterCoordinatePeriodsR55.split_generates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroOuterCoordinatePeriodsR55
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOuterCoordinatePeriodsR55.outerQuotient_value
feit_report_type Feit.E6ZeroOuterCoordinatePeriodsR55.outerQuotient_value
#print Feit.E6ZeroOuterCoordinatePeriodsR55.outerQuotient_value
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOuterCoordinatePeriodsR55.cyclic_period
feit_report_type Feit.E6ZeroOuterCoordinatePeriodsR55.cyclic_period
#print Feit.E6ZeroOuterCoordinatePeriodsR55.cyclic_period
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOuterCoordinatePeriodsR55.cyclic_generates
feit_report_type Feit.E6ZeroOuterCoordinatePeriodsR55.cyclic_generates
#print Feit.E6ZeroOuterCoordinatePeriodsR55.cyclic_generates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOuterCoordinatePeriodsR55.split_graph_cover
feit_report_type Feit.E6ZeroOuterCoordinatePeriodsR55.split_graph_cover
#print Feit.E6ZeroOuterCoordinatePeriodsR55.split_graph_cover
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOuterCoordinatePeriodsR55.split_periods
feit_report_type Feit.E6ZeroOuterCoordinatePeriodsR55.split_periods
#print Feit.E6ZeroOuterCoordinatePeriodsR55.split_periods
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOuterCoordinatePeriodsR55.split_generates
feit_report_type Feit.E6ZeroOuterCoordinatePeriodsR55.split_generates
#print Feit.E6ZeroOuterCoordinatePeriodsR55.split_generates

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroOuterCoordinatePeriodsR55] do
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
