import Feit.AxiomGate
import Feit.E6TwistedAntiA3InnerR54

/-! First new-only audit of the actual ANTI9 four-letter longest-unit inner action.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6TwistedAntiA3InnerR54.delta_mul_simple,
      `Feit.E6TwistedAntiA3InnerR54.simpleUnit,
      `Feit.E6TwistedAntiA3InnerR54.simpleUnit_val,
      `Feit.E6TwistedAntiA3InnerR54.deltaUnit,
      `Feit.E6TwistedAntiA3InnerR54.deltaUnit_val,
      `Feit.E6TwistedAntiA3InnerR54.deltaUnit_conjugates_simple,
      `Feit.E6TwistedAntiA3InnerR54.componentLongestUnit,
      `Feit.E6TwistedAntiA3InnerR54.componentLongestUnit_val,
      `Feit.E6TwistedAntiA3InnerR54.image_opposition,
      `Feit.E6TwistedAntiA3InnerR54.same_component_inner,
      `Feit.E6TwistedAntiA3InnerR54.same_normalized_component] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedAntiA3InnerR54
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.delta_mul_simple
feit_report_type Feit.E6TwistedAntiA3InnerR54.delta_mul_simple
#print Feit.E6TwistedAntiA3InnerR54.delta_mul_simple
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.simpleUnit
feit_report_type Feit.E6TwistedAntiA3InnerR54.simpleUnit
#print Feit.E6TwistedAntiA3InnerR54.simpleUnit
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.simpleUnit_val
feit_report_type Feit.E6TwistedAntiA3InnerR54.simpleUnit_val
#print Feit.E6TwistedAntiA3InnerR54.simpleUnit_val
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.deltaUnit
feit_report_type Feit.E6TwistedAntiA3InnerR54.deltaUnit
#print Feit.E6TwistedAntiA3InnerR54.deltaUnit
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.deltaUnit_val
feit_report_type Feit.E6TwistedAntiA3InnerR54.deltaUnit_val
#print Feit.E6TwistedAntiA3InnerR54.deltaUnit_val
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.deltaUnit_conjugates_simple
feit_report_type Feit.E6TwistedAntiA3InnerR54.deltaUnit_conjugates_simple
#print Feit.E6TwistedAntiA3InnerR54.deltaUnit_conjugates_simple
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.componentLongestUnit
feit_report_type Feit.E6TwistedAntiA3InnerR54.componentLongestUnit
#print Feit.E6TwistedAntiA3InnerR54.componentLongestUnit
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.componentLongestUnit_val
feit_report_type Feit.E6TwistedAntiA3InnerR54.componentLongestUnit_val
#print Feit.E6TwistedAntiA3InnerR54.componentLongestUnit_val
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.image_opposition
feit_report_type Feit.E6TwistedAntiA3InnerR54.image_opposition
#print Feit.E6TwistedAntiA3InnerR54.image_opposition
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.same_component_inner
feit_report_type Feit.E6TwistedAntiA3InnerR54.same_component_inner
#print Feit.E6TwistedAntiA3InnerR54.same_component_inner
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiA3InnerR54.same_normalized_component
feit_report_type Feit.E6TwistedAntiA3InnerR54.same_normalized_component
#print Feit.E6TwistedAntiA3InnerR54.same_normalized_component

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedAntiA3InnerR54] do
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

