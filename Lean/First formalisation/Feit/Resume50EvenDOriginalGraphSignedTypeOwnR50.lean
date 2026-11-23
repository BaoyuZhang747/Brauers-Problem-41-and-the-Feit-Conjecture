import Feit.AxiomGate
import Feit.EvenDOriginalGraphSignedTypeR50

/-! New-only signed torus type/dual inverse audit. Two serialized values,
limited controls and qualified20k type reports; one gate and inventory.
Original rational torus/dual source applicability remains explicit. No old
symmetry or graph/cocharacter audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalGraphSignedTypeR50.original_signed_type_commutes_graph,
    `Feit.EvenDOriginalGraphSignedTypeR50.original_dual_signed_type_commutes_graph] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalGraphSignedTypeR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphSignedTypeR50.original_signed_type_commutes_graph
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGraphSignedTypeR50.original_dual_signed_type_commutes_graph
feit_report_type Feit.EvenDOriginalGraphSignedTypeR50.original_signed_type_commutes_graph
feit_report_type Feit.EvenDOriginalGraphSignedTypeR50.original_dual_signed_type_commutes_graph

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalGraphSignedTypeR50] do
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
