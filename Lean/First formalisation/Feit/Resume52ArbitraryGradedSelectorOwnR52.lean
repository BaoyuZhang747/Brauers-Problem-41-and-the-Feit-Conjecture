import Feit.AxiomGate
import Feit.ArbitraryGradedSelectorR52

/-! First new-only audit of the original arbitrary-N graded selector joins.
No R2 projector or R33 cover declaration is re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.ArbitraryGradedSelectorR52.lower_irreducible,
      `Feit.ArbitraryGradedSelectorR52.intersectionCharacter,
      `Feit.ArbitraryGradedSelectorR52.intersectionCharacter_apply,
      `Feit.ArbitraryGradedSelectorR52.intersectionCharacter_field,
      `Feit.ArbitraryGradedSelectorR52.lower_affords_intersection,
      `Feit.ArbitraryGradedSelectorR52.matchedPair,
      `Feit.ArbitraryGradedSelectorR52.selectorRealization,
      `Feit.ArbitraryGradedSelectorR52.matched_selector,
      `Feit.ArbitraryGradedSelectorR52.source_graded_selector,
      `Feit.ArbitraryGradedSelectorR52.character_conclusions] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ArbitraryGradedSelectorR52
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitraryGradedSelectorR52.lower_irreducible
feit_report_type Feit.ArbitraryGradedSelectorR52.lower_irreducible
feit_report_type Feit.ArbitraryGradedSelectorR52.intersectionCharacter
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitraryGradedSelectorR52.intersectionCharacter_apply
feit_report_type Feit.ArbitraryGradedSelectorR52.intersectionCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitraryGradedSelectorR52.intersectionCharacter_field
feit_report_type Feit.ArbitraryGradedSelectorR52.intersectionCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitraryGradedSelectorR52.lower_affords_intersection
feit_report_type Feit.ArbitraryGradedSelectorR52.lower_affords_intersection
feit_report_type Feit.ArbitraryGradedSelectorR52.matchedPair
feit_report_type Feit.ArbitraryGradedSelectorR52.selectorRealization
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitraryGradedSelectorR52.matched_selector
feit_report_type Feit.ArbitraryGradedSelectorR52.matched_selector
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitraryGradedSelectorR52.source_graded_selector
feit_report_type Feit.ArbitraryGradedSelectorR52.source_graded_selector
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitraryGradedSelectorR52.character_conclusions
feit_report_type Feit.ArbitraryGradedSelectorR52.character_conclusions

#print Feit.ArbitraryGradedSelectorR52.matchedPair
#print Feit.ArbitraryGradedSelectorR52.source_graded_selector
#print Feit.ArbitraryGradedSelectorR52.character_conclusions

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.ArbitraryGradedSelectorR52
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
