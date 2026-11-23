import Feit.AxiomGate
import Feit.OddDOriginalComponentTwistsR55

/-! First new-only audit of the actual equal-label component action and same-character self-twist application.
Exact passed mathematical parent is mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalComponentTwistsR55.componentWord,
      `Feit.OddDOriginalComponentTwistsR55.original_label_fixed,
      `Feit.OddDOriginalComponentTwistsR55.original_component_twist,
      `Feit.OddDOriginalComponentTwistsR55.original_self_twist_iff,
      `Feit.OddDOriginalComponentTwistsR55.original_self_twists_card] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalComponentTwistsR55
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalComponentTwistsR55.original_label_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalComponentTwistsR55.original_component_twist
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalComponentTwistsR55.original_self_twist_iff
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalComponentTwistsR55.original_self_twists_card
feit_report_type Feit.OddDOriginalComponentTwistsR55.componentWord
#print Feit.OddDOriginalComponentTwistsR55.componentWord
feit_report_type Feit.OddDOriginalComponentTwistsR55.original_label_fixed
#print Feit.OddDOriginalComponentTwistsR55.original_label_fixed
feit_report_type Feit.OddDOriginalComponentTwistsR55.original_component_twist
#print Feit.OddDOriginalComponentTwistsR55.original_component_twist
feit_report_type Feit.OddDOriginalComponentTwistsR55.original_self_twist_iff
#print Feit.OddDOriginalComponentTwistsR55.original_self_twist_iff
feit_report_type Feit.OddDOriginalComponentTwistsR55.original_self_twists_card
#print Feit.OddDOriginalComponentTwistsR55.original_self_twists_card

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalComponentTwistsR55] do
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

