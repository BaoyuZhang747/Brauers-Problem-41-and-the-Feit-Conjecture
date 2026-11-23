import Feit.AxiomGate
import Feit.E8RankOneOriginalPairR48
import Feit.E8RankOneOriginalMatchedR48
import Feit.E8RankOneOriginalFieldsR48
import Feit.E8RankOneOriginalSeriesR48

/-! Focused new-only serialized expression checks for the original E8 rank-one
field-relative pair and exhaustive series connection. Only these four new
modules are checked. No old audit replay. This does not establish inhabitation
of the cited original-object dictionary or the pending full-actor adapter.
Printed pretty-printer elisions are not expression placeholders. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E8RankOneOriginalPairR48.exists_original_pair_over_lower_field, `Feit.E8RankOneOriginalMatchedR48.original_rank_one_matched, `Feit.E8RankOneOriginalFieldsR48.original_pair_field_le, `Feit.E8RankOneOriginalSeriesR48.original_series_matched] do
    let info ← getConstInfo declaration
    let some value ← pure (info.value? (allowOpaque := true))
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RankOneOriginalPairR48
feit_assert_module_axioms Feit.E8RankOneOriginalMatchedR48
feit_assert_module_axioms Feit.E8RankOneOriginalFieldsR48
feit_assert_module_axioms Feit.E8RankOneOriginalSeriesR48

feit_assert_no_direct_conclusion_hypothesis Feit.E8RankOneOriginalPairR48.exists_original_pair_over_lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.E8RankOneOriginalMatchedR48.original_rank_one_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E8RankOneOriginalFieldsR48.original_pair_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.E8RankOneOriginalSeriesR48.original_series_matched

feit_report_type Feit.E8RankOneOriginalPairR48.exists_original_pair_over_lower_field
feit_report_type Feit.E8RankOneOriginalMatchedR48.original_rank_one_matched
feit_report_type Feit.E8RankOneOriginalFieldsR48.original_pair_field_le
feit_report_type Feit.E8RankOneOriginalSeriesR48.original_series_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8RankOneOriginalPairR48, `Feit.E8RankOneOriginalMatchedR48, `Feit.E8RankOneOriginalFieldsR48, `Feit.E8RankOneOriginalSeriesR48] do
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
