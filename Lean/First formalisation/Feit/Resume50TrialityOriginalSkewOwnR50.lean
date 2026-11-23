import Feit.AxiomGate
import Feit.TrialityOriginalSkewSourceR50
import Feit.TrialityNontoralOriginalSkewMatchedR50

/-! First new-only audit of the final original T3 raw skew substitution.
Two stored values, two source/constructor type checks, two module gates and
full inventories, one limited conclusion control, four bounded type reports
and two definition prints. Exact mathematical parents must pass first.
Prior ProductTrace, normal-operator and scheme audits are not replayed.
Original geometric dictionary inhabitation remains separate; stable G3 and
varying V0 are not identified. Printed reports may elide; serialized checks
and full axiom gates remain exact. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalSkewSourceR50.comparisonData,
      `Feit.TrialityNontoralOriginalSkewMatchedR50.original_nontoral_from_skew_maps] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
  for declaration in #[
      `Feit.TrialityOriginalSkewSourceR50.SkewData,
      `Feit.TrialityOriginalSkewSourceR50.SkewData.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_SOURCE_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Source type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalSkewSourceR50
feit_assert_module_axioms Feit.TrialityNontoralOriginalSkewMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNontoralOriginalSkewMatchedR50.original_nontoral_from_skew_maps
feit_report_type Feit.TrialityOriginalSkewSourceR50.comparisonData
feit_report_type Feit.TrialityNontoralOriginalSkewMatchedR50.original_nontoral_from_skew_maps
feit_report_type Feit.TrialityOriginalSkewSourceR50.SkewData
feit_report_type Feit.TrialityOriginalSkewSourceR50.SkewData.mk
#print Feit.TrialityOriginalSkewSourceR50.comparisonData
#print Feit.TrialityOriginalSkewSourceR50.SkewData

run_cmd do
  let environment ← getEnv
  for moduleName in #[
      `Feit.TrialityOriginalSkewSourceR50,
      `Feit.TrialityNontoralOriginalSkewMatchedR50] do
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
