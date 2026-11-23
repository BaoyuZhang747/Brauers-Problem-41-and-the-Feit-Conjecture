import Feit.AxiomGate
import Feit.CyclicNormTwoGeneratorMatchingR51

/-! First new-only audit of actual two-generator crossed equality and its
same-upper Kummer-return consumer. Exact successful mathematical parent is
required; original single-phase/support/CRT applications remain separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
run_cmd do
  for declaration in #[
    `Feit.CyclicNormTwoGeneratorMatchingR51.eq_of_two_generators_and_kernel,
    `Feit.CyclicNormTwoGeneratorMatchingR51.returnLine_eq_kummer_two] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.CyclicNormTwoGeneratorMatchingR51
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicNormTwoGeneratorMatchingR51.eq_of_two_generators_and_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicNormTwoGeneratorMatchingR51.returnLine_eq_kummer_two
feit_report_type Feit.CyclicNormTwoGeneratorMatchingR51.eq_of_two_generators_and_kernel
feit_report_type Feit.CyclicNormTwoGeneratorMatchingR51.returnLine_eq_kummer_two

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.CyclicNormTwoGeneratorMatchingR51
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
