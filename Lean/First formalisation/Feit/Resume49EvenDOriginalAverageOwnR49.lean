import Feit.AxiomGate
import Feit.EvenDOriginalOneSpaceNondegenerateR49
import Feit.EvenDOriginalAveragedSymmetryR49

/-! New-only same rational one-space averaging audit. Five stored values
(one structural definition), four limited controls, two module gates and
inventories, four qualified20k type reports. Actual cyclic/rational source
applications remain explicit. No prior symmetry or graph audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalOneSpaceNondegenerateR49.original_fixed_one_space_nondegenerate,
    `Feit.EvenDOriginalAveragedSymmetryR49.oneSpace,
    `Feit.EvenDOriginalAveragedSymmetryR49.mem_oneSpace,
    `Feit.EvenDOriginalAveragedSymmetryR49.original_one_space_cyclic_fixed,
    `Feit.EvenDOriginalAveragedSymmetryR49.original_averaged_rational_odd_symmetry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalOneSpaceNondegenerateR49
feit_assert_module_axioms Feit.EvenDOriginalAveragedSymmetryR49
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalOneSpaceNondegenerateR49.original_fixed_one_space_nondegenerate
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalAveragedSymmetryR49.mem_oneSpace
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalAveragedSymmetryR49.original_one_space_cyclic_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalAveragedSymmetryR49.original_averaged_rational_odd_symmetry
feit_report_type Feit.EvenDOriginalOneSpaceNondegenerateR49.original_fixed_one_space_nondegenerate
feit_report_type Feit.EvenDOriginalAveragedSymmetryR49.oneSpace
feit_report_type Feit.EvenDOriginalAveragedSymmetryR49.original_one_space_cyclic_fixed
feit_report_type Feit.EvenDOriginalAveragedSymmetryR49.original_averaged_rational_odd_symmetry

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalOneSpaceNondegenerateR49,
    `Feit.EvenDOriginalAveragedSymmetryR49] do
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
