import Feit.AxiomGate
import Feit.TrialityTrivialKernelCoordinatesR56

/-! First new-only audit of the literal scalar-kernel carrier and support identification.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityTrivialKernelCoordinatesR56.kernel_operator,
      `Feit.TrialityTrivialKernelCoordinatesR56.kernel_scalar,
      `Feit.TrialityTrivialKernelCoordinatesR56.operator_scalarKernel,
      `Feit.TrialityTrivialKernelCoordinatesR56.scalarKernel_operator,
      `Feit.TrialityTrivialKernelCoordinatesR56.coordinates,
      `Feit.TrialityTrivialKernelCoordinatesR56.operator_mem_support_iff] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityTrivialKernelCoordinatesR56
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelCoordinatesR56.kernel_operator
feit_report_type Feit.TrialityTrivialKernelCoordinatesR56.kernel_operator
#print Feit.TrialityTrivialKernelCoordinatesR56.kernel_operator
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelCoordinatesR56.kernel_scalar
feit_report_type Feit.TrialityTrivialKernelCoordinatesR56.kernel_scalar
#print Feit.TrialityTrivialKernelCoordinatesR56.kernel_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelCoordinatesR56.operator_scalarKernel
feit_report_type Feit.TrialityTrivialKernelCoordinatesR56.operator_scalarKernel
#print Feit.TrialityTrivialKernelCoordinatesR56.operator_scalarKernel
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelCoordinatesR56.scalarKernel_operator
feit_report_type Feit.TrialityTrivialKernelCoordinatesR56.scalarKernel_operator
#print Feit.TrialityTrivialKernelCoordinatesR56.scalarKernel_operator
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelCoordinatesR56.coordinates
feit_report_type Feit.TrialityTrivialKernelCoordinatesR56.coordinates
#print Feit.TrialityTrivialKernelCoordinatesR56.coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelCoordinatesR56.operator_mem_support_iff
feit_report_type Feit.TrialityTrivialKernelCoordinatesR56.operator_mem_support_iff
#print Feit.TrialityTrivialKernelCoordinatesR56.operator_mem_support_iff

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityTrivialKernelCoordinatesR56] do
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
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Complete-inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Complete-inventory value contains a placeholder: {declaration}"

