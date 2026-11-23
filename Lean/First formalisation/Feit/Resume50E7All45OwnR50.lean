import Feit.AxiomGate
import Feit.E7OrderSixOriginalAll45R50

/-! First new-only audit of the internal all45 union. One stored theorem,
one module gate/inventory, one limited direct-conclusion control and one
qualified20k report. The single9 premise is an internal proof output and
must be instantiated by the actual original branch, not registered as cited
background. This audit does not certify same-family/residue/source applicability.
No prior branch audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7OrderSixOriginalAll45R50.original_all45_of_single] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalAll45R50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalAll45R50.original_all45_of_single
feit_report_type Feit.E7OrderSixOriginalAll45R50.original_all45_of_single

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderSixOriginalAll45R50] do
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
