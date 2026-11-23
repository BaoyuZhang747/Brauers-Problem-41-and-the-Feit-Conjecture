import Feit.AxiomGate
import Feit.TrialityTrivialKernelFullBasisR56

/-! First new-only audit of the full actual-cell basis of the same literal trivial-source representation.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityTrivialKernelFullBasisR56.cellGenerator,
      `Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_ne_zero,
      `Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_support,
      `Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_line,
      `Feit.TrialityTrivialKernelFullBasisR56.basis,
      `Feit.TrialityTrivialKernelFullBasisR56.basis_apply,
      `Feit.TrialityTrivialKernelFullBasisR56.reconstruction] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityTrivialKernelFullBasisR56
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelFullBasisR56.cellGenerator
feit_report_type Feit.TrialityTrivialKernelFullBasisR56.cellGenerator
#print Feit.TrialityTrivialKernelFullBasisR56.cellGenerator
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_ne_zero
feit_report_type Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_ne_zero
#print Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_support
feit_report_type Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_support
#print Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_support
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_line
feit_report_type Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_line
#print Feit.TrialityTrivialKernelFullBasisR56.cellGenerator_line
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelFullBasisR56.basis
feit_report_type Feit.TrialityTrivialKernelFullBasisR56.basis
#print Feit.TrialityTrivialKernelFullBasisR56.basis
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelFullBasisR56.basis_apply
feit_report_type Feit.TrialityTrivialKernelFullBasisR56.basis_apply
#print Feit.TrialityTrivialKernelFullBasisR56.basis_apply
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTrivialKernelFullBasisR56.reconstruction
feit_report_type Feit.TrialityTrivialKernelFullBasisR56.reconstruction
#print Feit.TrialityTrivialKernelFullBasisR56.reconstruction

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityTrivialKernelFullBasisR56] do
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

