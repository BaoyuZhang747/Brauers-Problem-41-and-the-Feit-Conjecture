import Feit.AxiomGate
import Feit.E8OriginalComponentCuspidalityR49

/-! New-only audit of the two original component-cuspidality deductions.
The retained central-quotient cusp transfer, tensor injection and earlier E8
finite proofs are not replayed. Original parabolic/radical exhaustion and character-model source
applicability remain separate; type reports are bounded and direct-premise
controls are syntactic checks only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E8OriginalComponentCuspidalityR49.original_adjoint_component_cuspidality,
    `Feit.E8OriginalComponentCuspidalityR49.original_jordan_component_cuspidality] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8OriginalComponentCuspidalityR49
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalComponentCuspidalityR49.original_adjoint_component_cuspidality
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalComponentCuspidalityR49.original_jordan_component_cuspidality
feit_report_type Feit.E8OriginalComponentCuspidalityR49.original_adjoint_component_cuspidality
feit_report_type Feit.E8OriginalComponentCuspidalityR49.original_jordan_component_cuspidality

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8OriginalComponentCuspidalityR49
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
