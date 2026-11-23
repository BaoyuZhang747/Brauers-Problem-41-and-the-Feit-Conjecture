import Feit.AxiomGate
import Feit.E8CubicOriginalSupportedDepletionR51

/-! First new-only original supported-exponent audit; exact actual parent required. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 5000

run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalSupportedDepletionR51.exists_original_supported_exponent] do
    let info ← getConstInfo declaration
    let some value ← pure (info.value? (allowOpaque := true))
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected expression contains placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalSupportedDepletionR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalSupportedDepletionR51.exists_original_supported_exponent
feit_report_type Feit.E8CubicOriginalSupportedDepletionR51.exists_original_supported_exponent

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8CubicOriginalSupportedDepletionR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
