import Feit.AxiomGate
import Feit.EvenDOriginalInnerSeriesNormalizerR50
import Feit.EvenDOriginalDualSeriesRootR50

/-! First new-only D3/D4-to-D5 connection audit. Four serialized values
(one structural abbreviation), three limited direct-premise controls and
qualified bounded type reports, two complete module gates/inventories.
The original rational quotient convention, selected geometric lift/dual
square and source applicability remain explicit. The entire even-D claim
stays held; prior norm/Lang/actor audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalInnerSeriesNormalizerR50.innerPair,
    `Feit.EvenDOriginalInnerSeriesNormalizerR50.original_Levi_inner_mem,
    `Feit.EvenDOriginalInnerSeriesNormalizerR50.original_inner_iff,
    `Feit.EvenDOriginalDualSeriesRootR50.exists_original_dual_series_root] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalInnerSeriesNormalizerR50
feit_assert_module_axioms Feit.EvenDOriginalDualSeriesRootR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalInnerSeriesNormalizerR50.original_Levi_inner_mem
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalInnerSeriesNormalizerR50.original_inner_iff
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDualSeriesRootR50.exists_original_dual_series_root
feit_report_type Feit.EvenDOriginalInnerSeriesNormalizerR50.original_Levi_inner_mem
feit_report_type Feit.EvenDOriginalInnerSeriesNormalizerR50.original_inner_iff
feit_report_type Feit.EvenDOriginalDualSeriesRootR50.exists_original_dual_series_root

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalInnerSeriesNormalizerR50,
      `Feit.EvenDOriginalDualSeriesRootR50] do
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
