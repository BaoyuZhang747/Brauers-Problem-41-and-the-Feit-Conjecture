import Feit.AxiomGate
import Feit.E6TwistedAntiOriginalRestrictionR54

/-! First new-only audit of the actual order-two/four anti-series restriction composition.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6TwistedAntiOriginalRestrictionR54.not_isConj,
      `Feit.E6TwistedAntiOriginalRestrictionR54.nontrivial_twist_ne,
      `Feit.E6TwistedAntiOriginalRestrictionR54.restriction_pairing,
      `Feit.E6TwistedAntiOriginalRestrictionR54.restriction_irreducible,
      `Feit.E6TwistedAntiOriginalRestrictionR54.restrictedCharacter,
      `Feit.E6TwistedAntiOriginalRestrictionR54.restrictedCharacter_trace,
      `Feit.E6TwistedAntiOriginalRestrictionR54.actual_restriction,
      `Feit.E6TwistedAntiOriginalRestrictionR54.restriction_injective] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedAntiOriginalRestrictionR54
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRestrictionR54.not_isConj
feit_report_type Feit.E6TwistedAntiOriginalRestrictionR54.not_isConj
#print Feit.E6TwistedAntiOriginalRestrictionR54.not_isConj
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRestrictionR54.nontrivial_twist_ne
feit_report_type Feit.E6TwistedAntiOriginalRestrictionR54.nontrivial_twist_ne
#print Feit.E6TwistedAntiOriginalRestrictionR54.nontrivial_twist_ne
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRestrictionR54.restriction_pairing
feit_report_type Feit.E6TwistedAntiOriginalRestrictionR54.restriction_pairing
#print Feit.E6TwistedAntiOriginalRestrictionR54.restriction_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRestrictionR54.restriction_irreducible
feit_report_type Feit.E6TwistedAntiOriginalRestrictionR54.restriction_irreducible
#print Feit.E6TwistedAntiOriginalRestrictionR54.restriction_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRestrictionR54.restrictedCharacter
feit_report_type Feit.E6TwistedAntiOriginalRestrictionR54.restrictedCharacter
#print Feit.E6TwistedAntiOriginalRestrictionR54.restrictedCharacter
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRestrictionR54.restrictedCharacter_trace
feit_report_type Feit.E6TwistedAntiOriginalRestrictionR54.restrictedCharacter_trace
#print Feit.E6TwistedAntiOriginalRestrictionR54.restrictedCharacter_trace
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRestrictionR54.actual_restriction
feit_report_type Feit.E6TwistedAntiOriginalRestrictionR54.actual_restriction
#print Feit.E6TwistedAntiOriginalRestrictionR54.actual_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRestrictionR54.restriction_injective
feit_report_type Feit.E6TwistedAntiOriginalRestrictionR54.restriction_injective
#print Feit.E6TwistedAntiOriginalRestrictionR54.restriction_injective

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedAntiOriginalRestrictionR54] do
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

