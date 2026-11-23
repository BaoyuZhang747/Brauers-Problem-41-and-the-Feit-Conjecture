import Feit.AxiomGate
import Feit.E7A1D6OriginalRelativeExclusionR57

/-! Focused first-own: same original D4 quotient blocks and actual Gamma exclusion. New declarations only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7A1D6OriginalRelativeExclusionR57.rootCoordinates, `Feit.E7A1D6OriginalRelativeExclusionR57.PreservesBlocks, `Feit.E7A1D6OriginalRelativeExclusionR57.reflection_vector_in_one_block, `Feit.E7A1D6OriginalRelativeExclusionR57.first_coefficient_even_of_one_block, `Feit.E7A1D6OriginalRelativeExclusionR57.gamma_first_coefficient_even] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A1D6OriginalRelativeExclusionR57
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalRelativeExclusionR57.reflection_vector_in_one_block
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalRelativeExclusionR57.first_coefficient_even_of_one_block
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalRelativeExclusionR57.gamma_first_coefficient_even

feit_report_type Feit.E7A1D6OriginalRelativeExclusionR57.rootCoordinates
#print Feit.E7A1D6OriginalRelativeExclusionR57.rootCoordinates
feit_report_type Feit.E7A1D6OriginalRelativeExclusionR57.PreservesBlocks
#print Feit.E7A1D6OriginalRelativeExclusionR57.PreservesBlocks
feit_report_type Feit.E7A1D6OriginalRelativeExclusionR57.reflection_vector_in_one_block
#print Feit.E7A1D6OriginalRelativeExclusionR57.reflection_vector_in_one_block
feit_report_type Feit.E7A1D6OriginalRelativeExclusionR57.first_coefficient_even_of_one_block
#print Feit.E7A1D6OriginalRelativeExclusionR57.first_coefficient_even_of_one_block
feit_report_type Feit.E7A1D6OriginalRelativeExclusionR57.gamma_first_coefficient_even
#print Feit.E7A1D6OriginalRelativeExclusionR57.gamma_first_coefficient_even

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A1D6OriginalRelativeExclusionR57] do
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
