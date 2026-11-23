import Feit.AxiomGate
import Feit.E7A1D6OriginalQuotientLineR57

/-! Focused first-own: same perfect cover and canonical ambient quotient line. New declarations only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7A1D6OriginalQuotientLineR57.line_kernel, `Feit.E7A1D6OriginalQuotientLineR57.quotientLine, `Feit.E7A1D6OriginalQuotientLineR57.quotientLine_comp, `Feit.E7A1D6OriginalQuotientLineR57.quotientLine_ne_one] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A1D6OriginalQuotientLineR57
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalQuotientLineR57.line_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalQuotientLineR57.quotientLine_comp
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalQuotientLineR57.quotientLine_ne_one

feit_report_type Feit.E7A1D6OriginalQuotientLineR57.quotientLine
#print Feit.E7A1D6OriginalQuotientLineR57.quotientLine
feit_report_type Feit.E7A1D6OriginalQuotientLineR57.line_kernel
#print Feit.E7A1D6OriginalQuotientLineR57.line_kernel
feit_report_type Feit.E7A1D6OriginalQuotientLineR57.quotientLine_comp
#print Feit.E7A1D6OriginalQuotientLineR57.quotientLine_comp
feit_report_type Feit.E7A1D6OriginalQuotientLineR57.quotientLine_ne_one
#print Feit.E7A1D6OriginalQuotientLineR57.quotientLine_ne_one

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A1D6OriginalQuotientLineR57] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains a placeholder: {declaration}"
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
