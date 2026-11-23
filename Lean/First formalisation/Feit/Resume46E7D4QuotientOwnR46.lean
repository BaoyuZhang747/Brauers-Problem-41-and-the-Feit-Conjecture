import Feit.AxiomGate
import Feit.E7D4OriginalAdjointAlignmentR46
import Feit.E7D4OriginalQuotientConclusionR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Two new regular/adjoint alignment and raw quotient conclusion modules
only. Four selected serialized checks, three limited direct-premise
controls, three qualified reports and two inventories. This records the
precise source boundary; it does not prove concrete GM applicability,
quotient geometry or Jordan normalization. No earlier audit replay. -/

run_cmd do
  for declaration in #[`Feit.E7D4OriginalAdjointAlignmentR46.original_character_alignment,
      `Feit.E7D4OriginalAdjointAlignmentR46.original_trace_alignment,
      `Feit.E7D4OriginalAdjointAlignmentR46.original_cover_trace,
      `Feit.E7D4OriginalQuotientConclusionR46.original_all98_from_quotient] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7D4OriginalAdjointAlignmentR46
feit_assert_module_axioms Feit.E7D4OriginalQuotientConclusionR46

feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalAdjointAlignmentR46.original_trace_alignment
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalAdjointAlignmentR46.original_cover_trace
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalQuotientConclusionR46.original_all98_from_quotient

feit_report_type Feit.E7D4OriginalAdjointAlignmentR46.original_trace_alignment
feit_report_type Feit.E7D4OriginalAdjointAlignmentR46.original_cover_trace
feit_report_type Feit.E7D4OriginalQuotientConclusionR46.original_all98_from_quotient

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7D4OriginalAdjointAlignmentR46,
      `Feit.E7D4OriginalQuotientConclusionR46] do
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
