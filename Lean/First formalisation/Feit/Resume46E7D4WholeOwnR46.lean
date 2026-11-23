import Feit.AxiomGate
import Feit.E7D4OriginalSingleSeriesJoinR46
import Feit.E7D4OriginalAllNinetyEightR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Two new exact-series join/whole98 modules only. Four selected serialized
checks, three limited direct-premise controls, three qualified type reports,
and two inventories. Earlier six-module audit is not replayed. This audit
does not validate the coherent regular/adjoint trace correspondence input;
the original source-applicability qualification remains explicit. -/

run_cmd do
  for declaration in #[`Feit.E7D4OriginalSingleSeriesJoinR46.original_single_occurrence,
      `Feit.E7D4OriginalSingleSeriesJoinR46.original_single_series,
      `Feit.E7D4OriginalSingleSeriesJoinR46.original_adjoint_single_series,
      `Feit.E7D4OriginalAllNinetyEightR46.original_all98] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7D4OriginalSingleSeriesJoinR46
feit_assert_module_axioms Feit.E7D4OriginalAllNinetyEightR46

feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalSingleSeriesJoinR46.original_single_series
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalSingleSeriesJoinR46.original_adjoint_single_series
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalAllNinetyEightR46.original_all98

feit_report_type Feit.E7D4OriginalSingleSeriesJoinR46.original_single_series
feit_report_type Feit.E7D4OriginalSingleSeriesJoinR46.original_adjoint_single_series
feit_report_type Feit.E7D4OriginalAllNinetyEightR46.original_all98

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7D4OriginalSingleSeriesJoinR46,
      `Feit.E7D4OriginalAllNinetyEightR46] do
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
