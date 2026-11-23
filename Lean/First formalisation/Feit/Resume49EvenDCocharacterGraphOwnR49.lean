import Feit.AxiomGate
import Feit.EvenDOriginalCocharacterLeviR49
import Feit.EvenDOriginalGraphObstructionR49
import Feit.EvenDOriginalDiagonalLeviR49

/-! Three new original D1 joins only. Seven selected values include three
structural definitions; four limited controls, three gates/inventories/type reports.
Actual spectral/block/cocharacter application remains separately qualified;
whole even-D hold and printed-elision caveat remain. No prior audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalCocharacterLeviR49.pairing,
    `Feit.EvenDOriginalCocharacterLeviR49.rootValue,
    `Feit.EvenDOriginalCocharacterLeviR49.generated,
    `Feit.EvenDOriginalCocharacterLeviR49.original_centralizer_is_proper_cocharacter_Levi,
    `Feit.EvenDOriginalGraphObstructionR49.original_graph_fixed_class_has_one_eigenvalue,
    `Feit.EvenDOriginalDiagonalLeviR49.original_label_support,
    `Feit.EvenDOriginalDiagonalLeviR49.original_diagonal_centralizer_is_proper_Levi] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalCocharacterLeviR49
feit_assert_module_axioms Feit.EvenDOriginalGraphObstructionR49
feit_assert_module_axioms Feit.EvenDOriginalDiagonalLeviR49
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCocharacterLeviR49.original_centralizer_is_proper_cocharacter_Levi
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphObstructionR49.original_graph_fixed_class_has_one_eigenvalue
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDiagonalLeviR49.original_label_support
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDiagonalLeviR49.original_diagonal_centralizer_is_proper_Levi
feit_report_type Feit.EvenDOriginalDiagonalLeviR49.original_diagonal_centralizer_is_proper_Levi
feit_report_type Feit.EvenDOriginalCocharacterLeviR49.original_centralizer_is_proper_cocharacter_Levi
feit_report_type Feit.EvenDOriginalGraphObstructionR49.original_graph_fixed_class_has_one_eigenvalue

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.EvenDOriginalCocharacterLeviR49,
    `Feit.EvenDOriginalGraphObstructionR49,
    `Feit.EvenDOriginalDiagonalLeviR49] do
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
