import Feit.AxiomGate
import Feit.EvenDOriginalOneSpaceDescentR49
import Feit.EvenDOriginalGraphRationalOneSpaceR49
import Feit.EvenDOriginalGraphRationalSymmetryR50
import Feit.EvenDOriginalGraphTorusCorrectionR50

/-! New-only original rational-descent/symmetry audit. Six selected
serialized theorem values and limited direct controls, four module gates
and inventories, six bounded type reports. Actual original natural-model
and quadratic/cyclic source applications remain explicit. No older
geometric graph or averaging audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalOneSpaceDescentR49.original_rational_fixed_vector,
    `Feit.EvenDOriginalOneSpaceDescentR49.original_rational_one_space_nontrivial,
    `Feit.EvenDOriginalGraphRationalOneSpaceR49.original_graph_class_rational_one_space,
    `Feit.EvenDOriginalGraphRationalSymmetryR50.original_graph_class_rational_odd_symmetry,
    `Feit.EvenDOriginalGraphTorusCorrectionR50.original_graph_fixed_torus,
    `Feit.EvenDOriginalGraphTorusCorrectionR50.original_fixed_torus_lang_correction] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalOneSpaceDescentR49
feit_assert_module_axioms Feit.EvenDOriginalGraphRationalOneSpaceR49
feit_assert_module_axioms Feit.EvenDOriginalGraphRationalSymmetryR50
feit_assert_module_axioms Feit.EvenDOriginalGraphTorusCorrectionR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalOneSpaceDescentR49.original_rational_fixed_vector
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalOneSpaceDescentR49.original_rational_one_space_nontrivial
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphRationalOneSpaceR49.original_graph_class_rational_one_space
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphRationalSymmetryR50.original_graph_class_rational_odd_symmetry
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphTorusCorrectionR50.original_graph_fixed_torus
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphTorusCorrectionR50.original_fixed_torus_lang_correction
feit_report_type Feit.EvenDOriginalOneSpaceDescentR49.original_rational_fixed_vector
feit_report_type Feit.EvenDOriginalOneSpaceDescentR49.original_rational_one_space_nontrivial
feit_report_type Feit.EvenDOriginalGraphRationalOneSpaceR49.original_graph_class_rational_one_space
feit_report_type Feit.EvenDOriginalGraphRationalSymmetryR50.original_graph_class_rational_odd_symmetry
feit_report_type Feit.EvenDOriginalGraphTorusCorrectionR50.original_graph_fixed_torus
feit_report_type Feit.EvenDOriginalGraphTorusCorrectionR50.original_fixed_torus_lang_correction

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalOneSpaceDescentR49,
    `Feit.EvenDOriginalGraphRationalOneSpaceR49,
    `Feit.EvenDOriginalGraphRationalSymmetryR50,
    `Feit.EvenDOriginalGraphTorusCorrectionR50] do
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
