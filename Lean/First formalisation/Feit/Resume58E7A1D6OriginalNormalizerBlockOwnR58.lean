import Feit.AxiomGate
import Feit.E7A1D6OriginalNormalizerBlockR58

/-! Focused first-own: same full-root normalizer square, derived quotient blocks and Gamma evaluation. No source inhabitant. New declarations only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7A1D6OriginalNormalizerBlockR58.hCoordinates, `Feit.E7A1D6OriginalNormalizerBlockR58.hProjection, `Feit.E7A1D6OriginalNormalizerBlockR58.hProjection_coordinates, `Feit.E7A1D6OriginalNormalizerBlockR58.alignedSection, `Feit.E7A1D6OriginalNormalizerBlockR58.hCoordinates_section, `Feit.E7A1D6OriginalNormalizerBlockR58.coordinateMap_section, `Feit.E7A1D6OriginalNormalizerBlockR58.NormalizerRootSquare, `Feit.E7A1D6OriginalNormalizerBlockR58.preservesBlocks_of_normalizer_square, `Feit.E7A1D6OriginalNormalizerBlockR58.gamma_even_from_normalizer_square, `Feit.E7A1D6OriginalNormalizerBlockR58.gamma_evaluation_from_normalizer_square] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A1D6OriginalNormalizerBlockR58
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalNormalizerBlockR58.hProjection_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalNormalizerBlockR58.hCoordinates_section
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalNormalizerBlockR58.coordinateMap_section
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalNormalizerBlockR58.preservesBlocks_of_normalizer_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalNormalizerBlockR58.gamma_even_from_normalizer_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalNormalizerBlockR58.gamma_evaluation_from_normalizer_square

feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.hCoordinates
#print Feit.E7A1D6OriginalNormalizerBlockR58.hCoordinates
feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.hProjection
#print Feit.E7A1D6OriginalNormalizerBlockR58.hProjection
feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.hProjection_coordinates
#print Feit.E7A1D6OriginalNormalizerBlockR58.hProjection_coordinates
feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.alignedSection
#print Feit.E7A1D6OriginalNormalizerBlockR58.alignedSection
feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.hCoordinates_section
#print Feit.E7A1D6OriginalNormalizerBlockR58.hCoordinates_section
feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.coordinateMap_section
#print Feit.E7A1D6OriginalNormalizerBlockR58.coordinateMap_section
feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.NormalizerRootSquare
#print Feit.E7A1D6OriginalNormalizerBlockR58.NormalizerRootSquare
feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.preservesBlocks_of_normalizer_square
#print Feit.E7A1D6OriginalNormalizerBlockR58.preservesBlocks_of_normalizer_square
feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.gamma_even_from_normalizer_square
#print Feit.E7A1D6OriginalNormalizerBlockR58.gamma_even_from_normalizer_square
feit_report_type Feit.E7A1D6OriginalNormalizerBlockR58.gamma_evaluation_from_normalizer_square
#print Feit.E7A1D6OriginalNormalizerBlockR58.gamma_evaluation_from_normalizer_square

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A1D6OriginalNormalizerBlockR58] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains a placeholder: {declaration}"
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
