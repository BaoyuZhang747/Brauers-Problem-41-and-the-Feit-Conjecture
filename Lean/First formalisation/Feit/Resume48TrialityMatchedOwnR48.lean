import Feit.AxiomGate
import Feit.TrialityOriginalJoinedMatchedR48
import Feit.TrialityNontoralOriginalMatchedR48
import Feit.TrialityToralOriginalMatchedR48

/-! Only the three new final matched modules are inspected here. The first
is an internal same-pair bridge; the two source callers construct its pair
and common return. Original source applicability/geometry stay explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityOriginalJoinedMatchedR48.same_pair_to_matched,
    `Feit.TrialityNontoralOriginalMatchedR48.original_nontoral_matched_from_compact_support,
    `Feit.TrialityToralOriginalMatchedR48.original_toral_matched_from_finite_levi] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalJoinedMatchedR48
feit_assert_module_axioms Feit.TrialityNontoralOriginalMatchedR48
feit_assert_module_axioms Feit.TrialityToralOriginalMatchedR48
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalJoinedMatchedR48.same_pair_to_matched
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralOriginalMatchedR48.original_nontoral_matched_from_compact_support
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityToralOriginalMatchedR48.original_toral_matched_from_finite_levi
feit_report_type Feit.TrialityOriginalJoinedMatchedR48.same_pair_to_matched
feit_report_type Feit.TrialityNontoralOriginalMatchedR48.original_nontoral_matched_from_compact_support
feit_report_type Feit.TrialityToralOriginalMatchedR48.original_toral_matched_from_finite_levi

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalJoinedMatchedR48,
      `Feit.TrialityNontoralOriginalMatchedR48,`Feit.TrialityToralOriginalMatchedR48] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
