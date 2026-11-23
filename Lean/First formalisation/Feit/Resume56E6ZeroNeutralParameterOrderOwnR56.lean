import Feit.AxiomGate
import Feit.E6ZeroNeutralParameterOrderR56

/-! First stored proof check of the three specific-neutral parameter order joins. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroNeutralParameterOrderR56.neutralLift_six,
      `Feit.E6ZeroNeutralParameterOrderR56.same_parameter_six,
      `Feit.E6ZeroNeutralParameterOrderR56.same_parameter_order_and_prime_to] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroNeutralParameterOrderR56
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroNeutralParameterOrderR56.neutralLift_six
feit_report_type Feit.E6ZeroNeutralParameterOrderR56.neutralLift_six
#print Feit.E6ZeroNeutralParameterOrderR56.neutralLift_six
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroNeutralParameterOrderR56.same_parameter_six
feit_report_type Feit.E6ZeroNeutralParameterOrderR56.same_parameter_six
#print Feit.E6ZeroNeutralParameterOrderR56.same_parameter_six
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroNeutralParameterOrderR56.same_parameter_order_and_prime_to
feit_report_type Feit.E6ZeroNeutralParameterOrderR56.same_parameter_order_and_prime_to
#print Feit.E6ZeroNeutralParameterOrderR56.same_parameter_order_and_prime_to

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroNeutralParameterOrderR56] do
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
