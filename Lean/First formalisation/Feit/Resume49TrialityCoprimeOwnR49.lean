import Feit.AxiomGate
import Feit.TrialityCoprimeFullOriginalR49

/-! New-only audit of the T2 full-quotient consumer and its original-S
full-stabilizer caller. All T2 source producers, selected actor and final
matched construction are reused. Actual original source applicability
remains explicit; these checks do not supply a source inhabitant. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityCoprimeFullQuotientMatchedR49.original_coprime_full_quotient_matched,
    `Feit.TrialityCoprimeFullOriginalR49.original_coprime_full_stabilizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityCoprimeFullQuotientMatchedR49
feit_assert_module_axioms Feit.TrialityCoprimeFullOriginalR49
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeFullQuotientMatchedR49.original_coprime_full_quotient_matched
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCoprimeFullOriginalR49.original_coprime_full_stabilizer
feit_report_type Feit.TrialityCoprimeFullQuotientMatchedR49.original_coprime_full_quotient_matched
feit_report_type Feit.TrialityCoprimeFullOriginalR49.original_coprime_full_stabilizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityCoprimeFullQuotientMatchedR49,
      `Feit.TrialityCoprimeFullOriginalR49] do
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
