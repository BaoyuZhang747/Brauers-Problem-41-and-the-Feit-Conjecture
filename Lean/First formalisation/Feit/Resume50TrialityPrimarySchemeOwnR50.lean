import Feit.AxiomGate
import Feit.TrialityOriginalPrimarySchemeSourceR50
import Feit.TrialityNontoralOriginalSchemeMatchedR50

/-! New-only T3 same primary scheme action/source audit. The original
rotated group/radical/Frobenius and normal-only DL source applications remain
explicit. No prior homogeneous action or local-pair proof audit is replayed.
Reports are bounded and may elide; stored expressions are checked separately. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityOriginalPrimarySchemeSourceR50.geometry,
    `Feit.TrialityOriginalPrimarySchemeSourceR50.fibreAction,
    `Feit.TrialityOriginalPrimarySchemeSourceR50.normalAction,
    `Feit.TrialityOriginalPrimarySchemeSourceR50.original_normal_restriction,
    `Feit.TrialityOriginalPrimarySchemeSourceR50.original_normal_trace,
    `Feit.TrialityOriginalPrimarySchemeSourceR50.originalSource,
    `Feit.TrialityOriginalPrimarySchemeSourceR50.original_primary_pair_from_scheme_maps,
    `Feit.TrialityNontoralOriginalSchemeMatchedR50.original_nontoral_from_scheme_maps] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
  for declaration in #[`Feit.TrialityOriginalPrimarySchemeSourceR50.SchemeData,
    `Feit.TrialityOriginalPrimarySchemeSourceR50.SchemeData.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_STRUCTURAL_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected serialized type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalPrimarySchemeSourceR50
feit_assert_module_axioms Feit.TrialityNontoralOriginalSchemeMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimarySchemeSourceR50.original_normal_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimarySchemeSourceR50.original_normal_trace
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPrimarySchemeSourceR50.original_primary_pair_from_scheme_maps
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralOriginalSchemeMatchedR50.original_nontoral_from_scheme_maps
feit_report_type Feit.TrialityNontoralOriginalSchemeMatchedR50.original_nontoral_from_scheme_maps
feit_report_type Feit.TrialityOriginalPrimarySchemeSourceR50.SchemeData.mk
feit_report_type Feit.TrialityOriginalPrimarySchemeSourceR50.originalSource
feit_report_type Feit.TrialityOriginalPrimarySchemeSourceR50.original_primary_pair_from_scheme_maps
#print Feit.TrialityOriginalPrimarySchemeSourceR50.fibreAction
#print Feit.TrialityOriginalPrimarySchemeSourceR50.normalAction

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalPrimarySchemeSourceR50,
      `Feit.TrialityNontoralOriginalSchemeMatchedR50] do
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
