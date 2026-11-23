import Feit.AxiomGate
import Feit.E8RealOddOriginalSourceCallerR51
import Feit.E8RealOddOriginalInducedCallerR51

/-! First focused audit of the source-to-original-realization callers.
The induction caller constructs the same beta and lambda internally.
Earlier return, coordinate, actor and extension audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8RealOddOriginalSourceCallerR51.original_source_realization,
      `Feit.E8RealOddOriginalInducedCallerR51.original_induced_source_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalSourceCallerR51
feit_assert_module_axioms Feit.E8RealOddOriginalInducedCallerR51

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8RealOddOriginalSourceCallerR51,
      `Feit.E8RealOddOriginalInducedCallerR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName}: {declaration} kind={kind}"

feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalSourceCallerR51.original_source_realization
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalInducedCallerR51.original_induced_source_realization
feit_report_type Feit.E8RealOddOriginalSourceCallerR51.original_source_realization
feit_report_type Feit.E8RealOddOriginalInducedCallerR51.original_induced_source_realization
set_option pp.proofs true in
#print Feit.E8RealOddOriginalSourceCallerR51.original_source_realization
set_option pp.proofs true in
#print Feit.E8RealOddOriginalInducedCallerR51.original_induced_source_realization
