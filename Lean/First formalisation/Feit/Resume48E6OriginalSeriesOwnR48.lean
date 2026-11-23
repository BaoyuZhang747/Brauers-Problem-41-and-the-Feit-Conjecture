import Feit.AxiomGate
import Feit.E6O8RegularInnerPairReuseR48
import Feit.E6O7OriginalLowerSeriesR48
import Feit.E6O8OriginalSeriesConclusionR48

/-! Only the new original series-compatibility/conclusion modules and exact
checked inner-pair alias. Four serialized checks, three gates/inventories, four
limited syntactic direct-conclusion controls and two qualified type reports.
The old positive/cyclic/regular proofs and audits are not replayed. These
checks do not inhabit cited original geometry or ordinary/cohomology inputs. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E6O8RegularInnerPairReuseR48.checked_inner_pair,
    `Feit.E6O7OriginalLowerSeriesR48.lower_equiv_conjugation,
    `Feit.E6O7OriginalLowerSeriesR48.original_actor_series,
    `Feit.E6O8OriginalSeriesConclusionR48.exists_original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6O8RegularInnerPairReuseR48
feit_assert_module_axioms Feit.E6O7OriginalLowerSeriesR48
feit_assert_module_axioms Feit.E6O8OriginalSeriesConclusionR48
feit_assert_no_direct_conclusion_hypothesis Feit.E6O8RegularInnerPairReuseR48.checked_inner_pair
feit_assert_no_direct_conclusion_hypothesis Feit.E6O7OriginalLowerSeriesR48.lower_equiv_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.E6O7OriginalLowerSeriesR48.original_actor_series
feit_assert_no_direct_conclusion_hypothesis Feit.E6O8OriginalSeriesConclusionR48.exists_original_realization
feit_report_type Feit.E6O7OriginalLowerSeriesR48.original_actor_series
feit_report_type Feit.E6O8OriginalSeriesConclusionR48.exists_original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6O8RegularInnerPairReuseR48,
      `Feit.E6O7OriginalLowerSeriesR48,
      `Feit.E6O8OriginalSeriesConclusionR48] do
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
