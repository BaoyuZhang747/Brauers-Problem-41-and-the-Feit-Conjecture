import Feit.AxiomGate
import Feit.E6TwistedAntiLowerFieldR54

/-! First new-only audit of the same corrected ANTI lower line and exact field construction.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6TwistedAntiLowerFieldR54.carrier_line_range,
      `Feit.E6TwistedAntiLowerFieldR54.carrier_line_field,
      `Feit.E6TwistedAntiLowerFieldR54.normal_restriction_field,
      `Feit.E6TwistedAntiLowerFieldR54.exists_corrected_line_fields] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedAntiLowerFieldR54
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLowerFieldR54.carrier_line_range
feit_report_type Feit.E6TwistedAntiLowerFieldR54.carrier_line_range
#print Feit.E6TwistedAntiLowerFieldR54.carrier_line_range
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLowerFieldR54.carrier_line_field
feit_report_type Feit.E6TwistedAntiLowerFieldR54.carrier_line_field
#print Feit.E6TwistedAntiLowerFieldR54.carrier_line_field
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLowerFieldR54.normal_restriction_field
feit_report_type Feit.E6TwistedAntiLowerFieldR54.normal_restriction_field
#print Feit.E6TwistedAntiLowerFieldR54.normal_restriction_field
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLowerFieldR54.exists_corrected_line_fields
feit_report_type Feit.E6TwistedAntiLowerFieldR54.exists_corrected_line_fields
#print Feit.E6TwistedAntiLowerFieldR54.exists_corrected_line_fields


run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedAntiLowerFieldR54] do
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

