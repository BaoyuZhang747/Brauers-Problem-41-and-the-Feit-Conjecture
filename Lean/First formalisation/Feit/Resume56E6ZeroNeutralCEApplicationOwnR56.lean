import Feit.AxiomGate
import Feit.E6ZeroNeutralCEApplicationR56

/-! First stored proof check of the three same-parameter CE application joins. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroNeutralCEApplicationR56.eligible_original_primes,
      `Feit.E6ZeroNeutralCEApplicationR56.basis_from_original_parameter,
      `Feit.E6ZeroNeutralCEApplicationR56.exists_same_upper_from_neutral] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroNeutralCEApplicationR56
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroNeutralCEApplicationR56.eligible_original_primes
feit_report_type Feit.E6ZeroNeutralCEApplicationR56.eligible_original_primes
#print Feit.E6ZeroNeutralCEApplicationR56.eligible_original_primes
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroNeutralCEApplicationR56.basis_from_original_parameter
feit_report_type Feit.E6ZeroNeutralCEApplicationR56.basis_from_original_parameter
#print Feit.E6ZeroNeutralCEApplicationR56.basis_from_original_parameter
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroNeutralCEApplicationR56.exists_same_upper_from_neutral
feit_report_type Feit.E6ZeroNeutralCEApplicationR56.exists_same_upper_from_neutral
#print Feit.E6ZeroNeutralCEApplicationR56.exists_same_upper_from_neutral

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroNeutralCEApplicationR56] do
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
