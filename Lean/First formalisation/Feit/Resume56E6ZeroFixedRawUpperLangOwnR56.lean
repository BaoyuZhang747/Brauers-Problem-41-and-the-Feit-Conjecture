import Feit.AxiomGate
import Feit.E6ZeroFixedRawUpperLangR56

/-! First new-only audit of four SAME original fixed-character raw neutral callers. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroFixedRawUpperLangR56.odd_split_from_original_fixed,
      `Feit.E6ZeroFixedRawUpperLangR56.odd_twisted_from_original_fixed,
      `Feit.E6ZeroFixedRawUpperLangR56.two_split_from_original_fixed,
      `Feit.E6ZeroFixedRawUpperLangR56.two_twisted_from_original_fixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroFixedRawUpperLangR56
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedRawUpperLangR56.odd_split_from_original_fixed
feit_report_type Feit.E6ZeroFixedRawUpperLangR56.odd_split_from_original_fixed
#print Feit.E6ZeroFixedRawUpperLangR56.odd_split_from_original_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedRawUpperLangR56.odd_twisted_from_original_fixed
feit_report_type Feit.E6ZeroFixedRawUpperLangR56.odd_twisted_from_original_fixed
#print Feit.E6ZeroFixedRawUpperLangR56.odd_twisted_from_original_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedRawUpperLangR56.two_split_from_original_fixed
feit_report_type Feit.E6ZeroFixedRawUpperLangR56.two_split_from_original_fixed
#print Feit.E6ZeroFixedRawUpperLangR56.two_split_from_original_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedRawUpperLangR56.two_twisted_from_original_fixed
feit_report_type Feit.E6ZeroFixedRawUpperLangR56.two_twisted_from_original_fixed
#print Feit.E6ZeroFixedRawUpperLangR56.two_twisted_from_original_fixed


run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroFixedRawUpperLangR56] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

