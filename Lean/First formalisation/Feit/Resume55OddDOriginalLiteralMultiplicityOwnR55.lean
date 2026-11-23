import Feit.AxiomGate
import Feit.OddDOriginalLiteralMultiplicityR55

/-! First new-only audit of the SAME literal projector centralizer action and multiplicity-one attachment.
Exact passed mathematical parent is mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalLiteralMultiplicityR55.originalAction,
      `Feit.OddDOriginalLiteralMultiplicityR55.originalAction_restrict,
      `Feit.OddDOriginalLiteralMultiplicityR55.exists_literal_multiplicity_free_pair] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalLiteralMultiplicityR55
feit_report_type Feit.OddDOriginalLiteralMultiplicityR55.originalAction
#print Feit.OddDOriginalLiteralMultiplicityR55.originalAction
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralMultiplicityR55.originalAction_restrict
feit_report_type Feit.OddDOriginalLiteralMultiplicityR55.originalAction_restrict
#print Feit.OddDOriginalLiteralMultiplicityR55.originalAction_restrict
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralMultiplicityR55.exists_literal_multiplicity_free_pair
feit_report_type Feit.OddDOriginalLiteralMultiplicityR55.exists_literal_multiplicity_free_pair
#print Feit.OddDOriginalLiteralMultiplicityR55.exists_literal_multiplicity_free_pair

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalLiteralMultiplicityR55] do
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

