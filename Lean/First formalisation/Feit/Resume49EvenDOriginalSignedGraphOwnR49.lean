import Feit.AxiomGate
import Feit.EvenDOriginalSymmetryFrobeniusR49
import Feit.EvenDOriginalSignedStabilizerR49
import Feit.EvenDOriginalGraphSignedR49
import Feit.EvenDOriginalGraphFixedSpaceR49

/-! New-only original symmetry/Frobenius and graph-class signed-normalizer
join: five serialized values and limited controls, four gates/inventories,
five qualified20k type reports. Actual source applicability and the whole
even-D hold remain explicit; no earlier proof or audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalSymmetryFrobeniusR49.original_symmetry_frobenius,
    `Feit.EvenDOriginalSignedStabilizerR49.odd_signed_fixed_weights_have_zero,
    `Feit.EvenDOriginalSignedStabilizerR49.original_odd_signed_stabilizer_has_one,
    `Feit.EvenDOriginalGraphSignedR49.original_graph_class_has_one_from_torus,
    `Feit.EvenDOriginalGraphFixedSpaceR49.original_graph_class_has_nonzero_fixed_space] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalSymmetryFrobeniusR49
feit_assert_module_axioms Feit.EvenDOriginalSignedStabilizerR49
feit_assert_module_axioms Feit.EvenDOriginalGraphSignedR49
feit_assert_module_axioms Feit.EvenDOriginalGraphFixedSpaceR49
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSymmetryFrobeniusR49.original_symmetry_frobenius
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSignedStabilizerR49.odd_signed_fixed_weights_have_zero
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSignedStabilizerR49.original_odd_signed_stabilizer_has_one
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphSignedR49.original_graph_class_has_one_from_torus
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphFixedSpaceR49.original_graph_class_has_nonzero_fixed_space
feit_report_type Feit.EvenDOriginalSymmetryFrobeniusR49.original_symmetry_frobenius
feit_report_type Feit.EvenDOriginalSignedStabilizerR49.odd_signed_fixed_weights_have_zero
feit_report_type Feit.EvenDOriginalSignedStabilizerR49.original_odd_signed_stabilizer_has_one
feit_report_type Feit.EvenDOriginalGraphSignedR49.original_graph_class_has_one_from_torus

feit_report_type Feit.EvenDOriginalGraphFixedSpaceR49.original_graph_class_has_nonzero_fixed_space

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalSymmetryFrobeniusR49,
    `Feit.EvenDOriginalSignedStabilizerR49,
    `Feit.EvenDOriginalGraphSignedR49,
    `Feit.EvenDOriginalGraphFixedSpaceR49] do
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
