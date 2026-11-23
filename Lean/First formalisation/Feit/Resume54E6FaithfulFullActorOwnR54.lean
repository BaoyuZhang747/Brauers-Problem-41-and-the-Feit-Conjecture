import Feit.AxiomGate
import Feit.E6FaithfulFullActorR54

/-! First new-only audit of the faithful E6 SAME-pair full-actor attachment.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6FaithfulFullActorR54.stabilizer_eq_action_range,
      `Feit.E6FaithfulFullActorR54.full_action_image,
      `Feit.E6FaithfulFullActorR54.pair_field_invariant,
      `Feit.E6FaithfulFullActorR54.preserve_pair,
      `Feit.E6FaithfulFullActorR54.preserve_pair_upper,
      `Feit.E6FaithfulFullActorR54.preserve_pair_lower,
      `Feit.E6FaithfulFullActorR54.preserve_pair_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6FaithfulFullActorR54
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulFullActorR54.stabilizer_eq_action_range
feit_report_type Feit.E6FaithfulFullActorR54.stabilizer_eq_action_range
#print Feit.E6FaithfulFullActorR54.stabilizer_eq_action_range
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulFullActorR54.full_action_image
feit_report_type Feit.E6FaithfulFullActorR54.full_action_image
#print Feit.E6FaithfulFullActorR54.full_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulFullActorR54.pair_field_invariant
feit_report_type Feit.E6FaithfulFullActorR54.pair_field_invariant
#print Feit.E6FaithfulFullActorR54.pair_field_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulFullActorR54.preserve_pair
feit_report_type Feit.E6FaithfulFullActorR54.preserve_pair
#print Feit.E6FaithfulFullActorR54.preserve_pair
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulFullActorR54.preserve_pair_upper
feit_report_type Feit.E6FaithfulFullActorR54.preserve_pair_upper
#print Feit.E6FaithfulFullActorR54.preserve_pair_upper
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulFullActorR54.preserve_pair_lower
feit_report_type Feit.E6FaithfulFullActorR54.preserve_pair_lower
#print Feit.E6FaithfulFullActorR54.preserve_pair_lower
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulFullActorR54.preserve_pair_field
feit_report_type Feit.E6FaithfulFullActorR54.preserve_pair_field
#print Feit.E6FaithfulFullActorR54.preserve_pair_field


run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6FaithfulFullActorR54] do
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

