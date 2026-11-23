import Feit.AxiomGate
import Feit.E6OriginalCoverSeriesCensusR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! New-only serialized-expression and axiom controls for the covering
series census. Source identification remains a separately recorded input;
the constructed pullback models, image count and centre action are checked. -/

run_cmd do
  for declaration in #[`Feit.E6OriginalCoverSeriesCensusR46.sourceRestriction, `Feit.E6OriginalCoverSeriesCensusR46.sourceRestriction_character, `Feit.E6OriginalCoverSeriesCensusR46.coverModel, `Feit.E6OriginalCoverSeriesCensusR46.coverMap, `Feit.E6OriginalCoverSeriesCensusR46.coverMap_apply, `Feit.E6OriginalCoverSeriesCensusR46.coverMap_injective, `Feit.E6OriginalCoverSeriesCensusR46.original_cover_image_card, `Feit.E6OriginalCoverSeriesCensusR46.original_cover_model_centre_trivial, `Feit.E6OriginalCoverSeriesCensusR46.original_covering_series_card, `Feit.E6OriginalCoverSeriesCensusR46.original_covering_proposition_two] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.E6OriginalCoverSeriesCensusR46

feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverSeriesCensusR46.coverMap_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverSeriesCensusR46.coverMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverSeriesCensusR46.original_cover_image_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverSeriesCensusR46.original_cover_model_centre_trivial
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverSeriesCensusR46.original_covering_series_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalCoverSeriesCensusR46.original_covering_proposition_two

feit_report_type Feit.E6OriginalCoverSeriesCensusR46.original_covering_proposition_two

run_cmd do
  let environment ← getEnv
  let some moduleIndex := environment.getModuleIdx? `Feit.E6OriginalCoverSeriesCensusR46
    | throwError "Missing inventory module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY Feit.E6OriginalCoverSeriesCensusR46 {declaration} {kind}"
