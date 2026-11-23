import Feit.AxiomGate
import Feit.E6ZeroFixedCharacterActorR55

/-! First new-only audit of ZERO fixed-character descent, same upper trace and full actor. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroFixedCharacterActorR55.central_kernel_le,
      `Feit.E6ZeroFixedCharacterActorR55.simpleCharacter,
      `Feit.E6ZeroFixedCharacterActorR55.simpleCharacter_apply,
      `Feit.E6ZeroFixedCharacterActorR55.simpleCharacter_field,
      `Feit.E6ZeroFixedCharacterActorR55.same_upper_normal_values,
      `Feit.E6ZeroFixedCharacterActorR55.same_upper_normal_irreducible,
      `Feit.E6ZeroFixedCharacterActorR55.same_upper_actor_range,
      `Feit.E6ZeroFixedCharacterActorR55.fixed_full_actor] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroFixedCharacterActorR55
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedCharacterActorR55.central_kernel_le
feit_report_type Feit.E6ZeroFixedCharacterActorR55.central_kernel_le
#print Feit.E6ZeroFixedCharacterActorR55.central_kernel_le
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedCharacterActorR55.simpleCharacter
feit_report_type Feit.E6ZeroFixedCharacterActorR55.simpleCharacter
#print Feit.E6ZeroFixedCharacterActorR55.simpleCharacter
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedCharacterActorR55.simpleCharacter_apply
feit_report_type Feit.E6ZeroFixedCharacterActorR55.simpleCharacter_apply
#print Feit.E6ZeroFixedCharacterActorR55.simpleCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedCharacterActorR55.simpleCharacter_field
feit_report_type Feit.E6ZeroFixedCharacterActorR55.simpleCharacter_field
#print Feit.E6ZeroFixedCharacterActorR55.simpleCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedCharacterActorR55.same_upper_normal_values
feit_report_type Feit.E6ZeroFixedCharacterActorR55.same_upper_normal_values
#print Feit.E6ZeroFixedCharacterActorR55.same_upper_normal_values
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedCharacterActorR55.same_upper_normal_irreducible
feit_report_type Feit.E6ZeroFixedCharacterActorR55.same_upper_normal_irreducible
#print Feit.E6ZeroFixedCharacterActorR55.same_upper_normal_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedCharacterActorR55.same_upper_actor_range
feit_report_type Feit.E6ZeroFixedCharacterActorR55.same_upper_actor_range
#print Feit.E6ZeroFixedCharacterActorR55.same_upper_actor_range
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedCharacterActorR55.fixed_full_actor
feit_report_type Feit.E6ZeroFixedCharacterActorR55.fixed_full_actor
#print Feit.E6ZeroFixedCharacterActorR55.fixed_full_actor

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroFixedCharacterActorR55] do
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

