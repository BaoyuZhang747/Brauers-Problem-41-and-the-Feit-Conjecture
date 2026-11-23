import Feit.AxiomGate
import Feit.TrialityPrimaryFiniteLeviLocalR48
import Feit.TrialityNontoralFiniteLeviConclusionR48

/-! New-only T3 audit. Precise geometric source applicability remains
separate from serialized expression, axiom and direct-hypothesis checks. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityPrimaryFiniteLeviLocalR48.primary_cover,
    `Feit.TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal,
    `Feit.TrialityPrimaryFiniteLeviLocalR48.original_primary_pair_from_compact_support,
    `Feit.TrialityNontoralFiniteLeviConclusionR48.Conclusion,
    `Feit.TrialityNontoralFiniteLeviConclusionR48.original_nontoral_conclusion_from_compact_support] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[`Feit.TrialityPrimaryFiniteLeviLocalR48.Source,
      `Feit.TrialityPrimaryFiniteLeviLocalR48.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_INPUT_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected input type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityPrimaryFiniteLeviLocalR48
feit_assert_module_axioms Feit.TrialityNontoralFiniteLeviConclusionR48
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrimaryFiniteLeviLocalR48.primary_cover
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrimaryFiniteLeviLocalR48.original_primary_pair_from_compact_support
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralFiniteLeviConclusionR48.original_nontoral_conclusion_from_compact_support
feit_report_type Feit.TrialityPrimaryFiniteLeviLocalR48.Source.mk
feit_report_type Feit.TrialityPrimaryFiniteLeviLocalR48.original_primary_pair_from_compact_support
feit_report_type Feit.TrialityNontoralFiniteLeviConclusionR48.original_nontoral_conclusion_from_compact_support
#print Feit.TrialityNontoralFiniteLeviConclusionR48.Conclusion

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityPrimaryFiniteLeviLocalR48,
      `Feit.TrialityNontoralFiniteLeviConclusionR48] do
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
