import Feit.AxiomGate
import Feit.EvenDOriginalSchemeRawSourceR50

/-! First new-only serialization audit of the direct original raw-source
constructor. Three stored values and their bounded types/bodies, one module
gate/full inventory and three limited direct-premise controls. This structural
assembly earns no separate mathematical theorem credit. Exact math parent
must pass first; actual original geometry and strict whole hold remain. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalSchemeRawSourceR50.original_corrected_equations,
    `Feit.EvenDOriginalSchemeRawSourceR50.original_raw_source_from_equations,
    `Feit.EvenDOriginalSchemeRawSourceR50.original_raw_source] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalSchemeRawSourceR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSchemeRawSourceR50.original_corrected_equations
feit_report_type Feit.EvenDOriginalSchemeRawSourceR50.original_corrected_equations
#print Feit.EvenDOriginalSchemeRawSourceR50.original_corrected_equations
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSchemeRawSourceR50.original_raw_source_from_equations
feit_report_type Feit.EvenDOriginalSchemeRawSourceR50.original_raw_source_from_equations
#print Feit.EvenDOriginalSchemeRawSourceR50.original_raw_source_from_equations
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSchemeRawSourceR50.original_raw_source
feit_report_type Feit.EvenDOriginalSchemeRawSourceR50.original_raw_source
#print Feit.EvenDOriginalSchemeRawSourceR50.original_raw_source

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalSchemeRawSourceR50] do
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
