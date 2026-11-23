import Feit.AxiomGate
import Feit.E7OddSameLangSourceGeometryR54

/-! First new-only audit of same-witness fixed-point cover lift to the original lower geometry. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7OddSameLangSourceGeometryR54.sourceImage, `Feit.E7OddSameLangSourceGeometryR54.sourceImage_le_normal, `Feit.E7OddSameLangSourceGeometryR54.lower_le_sourceImage, `Feit.E7OddSameLangSourceGeometryR54.correction_mem_sourceImage, `Feit.E7OddSameLangSourceGeometryR54.corrected_source_coset] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OddSameLangSourceGeometryR54
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddSameLangSourceGeometryR54.sourceImage_le_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddSameLangSourceGeometryR54.lower_le_sourceImage
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddSameLangSourceGeometryR54.correction_mem_sourceImage
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddSameLangSourceGeometryR54.corrected_source_coset

feit_report_type Feit.E7OddSameLangSourceGeometryR54.sourceImage
#print Feit.E7OddSameLangSourceGeometryR54.sourceImage
feit_report_type Feit.E7OddSameLangSourceGeometryR54.sourceImage_le_normal
#print Feit.E7OddSameLangSourceGeometryR54.sourceImage_le_normal
feit_report_type Feit.E7OddSameLangSourceGeometryR54.lower_le_sourceImage
#print Feit.E7OddSameLangSourceGeometryR54.lower_le_sourceImage
feit_report_type Feit.E7OddSameLangSourceGeometryR54.correction_mem_sourceImage
#print Feit.E7OddSameLangSourceGeometryR54.correction_mem_sourceImage
feit_report_type Feit.E7OddSameLangSourceGeometryR54.corrected_source_coset
#print Feit.E7OddSameLangSourceGeometryR54.corrected_source_coset

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OddSameLangSourceGeometryR54] do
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
