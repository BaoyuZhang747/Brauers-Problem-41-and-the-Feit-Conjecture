import Feit.AxiomGate
import Feit.E8CubicTernaryUnitKernelR51

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 24000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicTernaryUnitKernelR51.four,
    `Feit.E8CubicTernaryUnitKernelR51.four_order,
    `Feit.E8CubicTernaryUnitKernelR51.four_reduces_to_one,
    `Feit.E8CubicTernaryUnitKernelR51.reduction_kernel_eq_zpowers_four,
    `Feit.E8CubicTernaryUnitKernelR51.character_trivial_on_reduction_kernel] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicTernaryUnitKernelR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicTernaryUnitKernelR51.four_order
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicTernaryUnitKernelR51.four_reduces_to_one
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicTernaryUnitKernelR51.reduction_kernel_eq_zpowers_four
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicTernaryUnitKernelR51.character_trivial_on_reduction_kernel
feit_report_type Feit.E8CubicTernaryUnitKernelR51.four
feit_report_type Feit.E8CubicTernaryUnitKernelR51.four_order
feit_report_type Feit.E8CubicTernaryUnitKernelR51.four_reduces_to_one
feit_report_type Feit.E8CubicTernaryUnitKernelR51.reduction_kernel_eq_zpowers_four
feit_report_type Feit.E8CubicTernaryUnitKernelR51.character_trivial_on_reduction_kernel

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicTernaryUnitKernelR51
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing module data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | _ => "definition"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
