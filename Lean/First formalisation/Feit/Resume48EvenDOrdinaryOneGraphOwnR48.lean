import Feit.AxiomGate
import Feit.EvenDOriginalOrdinaryPreimageR48
import Feit.EvenDOriginalOneGraphOrdinaryLeviR48

/-! New-only ordinary-comparison/source/original-Levi audit. Five selected
values, three limited direct controls, two module gates/inventories and
three qualified type reports. The internal constructor intentionally takes
the contraction proved by the public selection theorem. Actual D geometry,
proper Levi and source applicability remain unresolved; printed elisions
remain qualified. This does not authorize whole promotion or replay audits. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalOrdinaryPreimageR48.RawSource.normalTrace,
    `Feit.EvenDOriginalOrdinaryPreimageR48.RawSource.sourceOfContraction,
    `Feit.EvenDOriginalOrdinaryPreimageR48.RawSource.exists_selected_source,
    `Feit.EvenDOriginalOneGraphOrdinaryLeviR48.original_lower_invariant,
    `Feit.EvenDOriginalOneGraphOrdinaryLeviR48.original_one_graph_ordinary_Levi] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.EvenDOriginalOrdinaryPreimageR48
feit_assert_module_axioms Feit.EvenDOriginalOneGraphOrdinaryLeviR48
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalOrdinaryPreimageR48.RawSource.exists_selected_source
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalOneGraphOrdinaryLeviR48.original_lower_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalOneGraphOrdinaryLeviR48.original_one_graph_ordinary_Levi
feit_report_type Feit.EvenDOriginalOrdinaryPreimageR48.RawSource.exists_selected_source
feit_report_type Feit.EvenDOriginalOneGraphOrdinaryLeviR48.original_lower_invariant
feit_report_type Feit.EvenDOriginalOneGraphOrdinaryLeviR48.original_one_graph_ordinary_Levi

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.EvenDOriginalOrdinaryPreimageR48,
    `Feit.EvenDOriginalOneGraphOrdinaryLeviR48] do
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
