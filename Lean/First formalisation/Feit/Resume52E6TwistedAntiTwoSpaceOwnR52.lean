import Feit.AxiomGate
import Feit.E6TwistedAntiTwoSpaceCircuitR52

/-! First new-only audit of the literal twisted E6 two-space circuit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected,
      `Feit.E6TwistedAntiTwoSpaceCircuitR52.fieldSquare,
      `Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_square,
      `Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_even_power,
      `Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_odd_power,
      `Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_period,
      `Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_even_f,
      `Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_odd_f] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedAntiTwoSpaceCircuitR52
feit_report_type Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected
feit_report_type Feit.E6TwistedAntiTwoSpaceCircuitR52.fieldSquare
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_square
feit_report_type Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_square
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_even_power
feit_report_type Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_even_power
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_odd_power
feit_report_type Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_odd_power
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_period
feit_report_type Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_period
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_even_f
feit_report_type Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_even_f
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_odd_f
feit_report_type Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_odd_f
#print Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected
#print Feit.E6TwistedAntiTwoSpaceCircuitR52.fieldSquare
#print Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_square
#print Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_even_power
#print Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_odd_power
#print Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_period
#print Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_even_f
#print Feit.E6TwistedAntiTwoSpaceCircuitR52.corrected_odd_f

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E6TwistedAntiTwoSpaceCircuitR52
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
