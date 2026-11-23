import Feit.AxiomGate
import Feit.TrialityTrivialKernelSupportLineR56

/-! First new-only audit of the same actual trivial-source delta operators and support line.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityTrivialKernelSupportLineR56.deltaKernel,
      `Feit.TrialityTrivialKernelSupportLineR56.deltaOperator,
      `Feit.TrialityTrivialKernelSupportLineR56.kernel_delta,
      `Feit.TrialityTrivialKernelSupportLineR56.delta_mem,
      `Feit.TrialityTrivialKernelSupportLineR56.delta_ne_zero,
      `Feit.TrialityTrivialKernelSupportLineR56.support_line] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityTrivialKernelSupportLineR56
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelSupportLineR56.deltaKernel
feit_report_type Feit.TrialityTrivialKernelSupportLineR56.deltaKernel
#print Feit.TrialityTrivialKernelSupportLineR56.deltaKernel
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelSupportLineR56.deltaOperator
feit_report_type Feit.TrialityTrivialKernelSupportLineR56.deltaOperator
#print Feit.TrialityTrivialKernelSupportLineR56.deltaOperator
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelSupportLineR56.kernel_delta
feit_report_type Feit.TrialityTrivialKernelSupportLineR56.kernel_delta
#print Feit.TrialityTrivialKernelSupportLineR56.kernel_delta
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelSupportLineR56.delta_mem
feit_report_type Feit.TrialityTrivialKernelSupportLineR56.delta_mem
#print Feit.TrialityTrivialKernelSupportLineR56.delta_mem
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelSupportLineR56.delta_ne_zero
feit_report_type Feit.TrialityTrivialKernelSupportLineR56.delta_ne_zero
#print Feit.TrialityTrivialKernelSupportLineR56.delta_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelSupportLineR56.support_line
feit_report_type Feit.TrialityTrivialKernelSupportLineR56.support_line
#print Feit.TrialityTrivialKernelSupportLineR56.support_line

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityTrivialKernelSupportLineR56] do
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

