import Feit.AxiomGate
import Feit.OddDOriginalCountBoundaryR57

/-! First audit of the literal counting-centralizer boundary. Two data maps retain full stored type/body gates; the two theorems have direct-conclusion controls. All module declarations are inventoried. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalCountBoundaryR57.countFixedMap,
      `Feit.OddDOriginalCountBoundaryR57.kernelBoundary,
      `Feit.OddDOriginalCountBoundaryR57.kernel_difference_value,
      `Feit.OddDOriginalCountBoundaryR57.original_count_boundary] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalCountBoundaryR57
feit_report_type Feit.OddDOriginalCountBoundaryR57.countFixedMap
#print Feit.OddDOriginalCountBoundaryR57.countFixedMap
feit_report_type Feit.OddDOriginalCountBoundaryR57.kernelBoundary
#print Feit.OddDOriginalCountBoundaryR57.kernelBoundary
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCountBoundaryR57.kernel_difference_value
feit_report_type Feit.OddDOriginalCountBoundaryR57.kernel_difference_value
#print Feit.OddDOriginalCountBoundaryR57.kernel_difference_value
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCountBoundaryR57.original_count_boundary
feit_report_type Feit.OddDOriginalCountBoundaryR57.original_count_boundary
#print Feit.OddDOriginalCountBoundaryR57.original_count_boundary

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalCountBoundaryR57] do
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

