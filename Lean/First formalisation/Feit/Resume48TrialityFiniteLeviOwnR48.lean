import Feit.AxiomGate
import Feit.TrialityCoprimeOriginalLowerR47
import Feit.TrialityFiniteLeviOriginalPairR47
import Feit.TrialityFiniteLeviOriginalLocalR48
import Feit.TrialityToralFiniteLeviConclusionR48

/-! Focused new-only audit of the literal T2 lower action and finite-Levi
compact-support consumer and its SAME original-preimage join. The source geometry/cohomology application is a
separate precise input; the checks below do not certify its applicability. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityCoprimeOriginalLowerR47.original_conjugation_preserves,
    `Feit.TrialityCoprimeOriginalLowerR47.lowerAction,
    `Feit.TrialityCoprimeOriginalLowerR47.lowerAction_val,
    `Feit.TrialityCoprimeOriginalLowerR47.lowerAction_unique,
    `Feit.TrialityCoprimeOriginalLowerR47.originalLowerEquiv,
    `Feit.TrialityCoprimeOriginalLowerR47.originalLowerEquiv_val,
    `Feit.TrialityFiniteLeviOriginalPairR47.signedVirtual,
    `Feit.TrialityFiniteLeviOriginalPairR47.signed_values,
    `Feit.TrialityFiniteLeviOriginalPairR47.signed_integer,
    `Feit.TrialityFiniteLeviOriginalPairR47.original_normal_pairing,
    `Feit.TrialityFiniteLeviOriginalPairR47.original_pair_from_compact_support,
    `Feit.TrialityFiniteLeviOriginalLocalR48.original_local_pair_from_compact_support,
    `Feit.TrialityFiniteLeviOriginalLocalR48.LocalConclusion,
    `Feit.TrialityToralFiniteLeviConclusionR48.Conclusion,
    `Feit.TrialityToralFiniteLeviConclusionR48.original_toral_conclusion_from_finite_levi] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[`Feit.TrialityFiniteLeviOriginalLocalR48.Source,
      `Feit.TrialityFiniteLeviOriginalLocalR48.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_INPUT_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected input type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityCoprimeOriginalLowerR47
feit_assert_module_axioms Feit.TrialityFiniteLeviOriginalPairR47
feit_assert_module_axioms Feit.TrialityFiniteLeviOriginalLocalR48
feit_assert_module_axioms Feit.TrialityToralFiniteLeviConclusionR48
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalLowerR47.original_conjugation_preserves
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalLowerR47.lowerAction_val
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalLowerR47.lowerAction_unique
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeOriginalLowerR47.originalLowerEquiv_val
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFiniteLeviOriginalPairR47.signed_values
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFiniteLeviOriginalPairR47.signed_integer
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFiniteLeviOriginalPairR47.original_normal_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFiniteLeviOriginalPairR47.original_pair_from_compact_support
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFiniteLeviOriginalLocalR48.original_local_pair_from_compact_support
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityToralFiniteLeviConclusionR48.original_toral_conclusion_from_finite_levi
feit_report_type Feit.TrialityToralFiniteLeviConclusionR48.original_toral_conclusion_from_finite_levi
feit_report_type Feit.TrialityFiniteLeviOriginalLocalR48.Source.mk
#print Feit.TrialityFiniteLeviOriginalLocalR48.LocalConclusion
#print Feit.TrialityToralFiniteLeviConclusionR48.Conclusion
feit_report_type Feit.TrialityFiniteLeviOriginalLocalR48.original_local_pair_from_compact_support
feit_report_type Feit.TrialityCoprimeOriginalLowerR47.originalLowerEquiv
feit_report_type Feit.TrialityFiniteLeviOriginalPairR47.original_pair_from_compact_support

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityCoprimeOriginalLowerR47, `Feit.TrialityFiniteLeviOriginalPairR47, `Feit.TrialityFiniteLeviOriginalLocalR48, `Feit.TrialityToralFiniteLeviConclusionR48] do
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
