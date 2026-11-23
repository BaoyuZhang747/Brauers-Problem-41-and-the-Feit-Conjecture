import Feit.AxiomGate
import Feit.E6ZeroOriginalComponentDiagramR58

/-! First stored proof check of the original seven-node E6 component permutation and its coherent ordered A2-factor cycle. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroOriginalComponentDiagramR58.original_component_node_images,
      `Feit.E6ZeroOriginalComponentDiagramR58.original_component_ordered_factors] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroOriginalComponentDiagramR58
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOriginalComponentDiagramR58.original_component_node_images
feit_report_type Feit.E6ZeroOriginalComponentDiagramR58.original_component_node_images
#print Feit.E6ZeroOriginalComponentDiagramR58.original_component_node_images
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOriginalComponentDiagramR58.original_component_ordered_factors
feit_report_type Feit.E6ZeroOriginalComponentDiagramR58.original_component_ordered_factors
#print Feit.E6ZeroOriginalComponentDiagramR58.original_component_ordered_factors

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroOriginalComponentDiagramR58] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"
