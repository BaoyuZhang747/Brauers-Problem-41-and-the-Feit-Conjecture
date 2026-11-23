import Feit.AxiomGate
import Feit.E7A7OriginalSourceConclusionR50

/-! First new-only audit of the original A7 stabilizer and all-clause join.
Two stored theorems, one module gate/inventory, two limited direct-conclusion
controls and two qualified20k type reports. Exact split/unitary source data,
positive field action and centre-only faithfulness remain separately bound.
The actual R45 both88/sign and original matched audits are reused without
replay; this audit alone does not certify original applicability. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7A7OriginalSourceConclusionR50.original_stabilizer,
    `Feit.E7A7OriginalSourceConclusionR50.original_a7_all_clauses] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A7OriginalSourceConclusionR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalSourceConclusionR50.original_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalSourceConclusionR50.original_a7_all_clauses
feit_report_type Feit.E7A7OriginalSourceConclusionR50.original_stabilizer
feit_report_type Feit.E7A7OriginalSourceConclusionR50.original_a7_all_clauses

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A7OriginalSourceConclusionR50] do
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
