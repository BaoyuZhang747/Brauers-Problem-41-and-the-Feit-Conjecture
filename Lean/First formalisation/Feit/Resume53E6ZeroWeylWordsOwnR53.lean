import Feit.AxiomGate
import Feit.E6ZeroOriginalWeylWordsR53

/-! First new-only audit of the six public E6 word declarations.
Admission requires the exact parent math to have actually passed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroOriginalWeylWordsR53.c,
      `Feit.E6ZeroOriginalWeylWordsR53.highestRoot,
      `Feit.E6ZeroOriginalWeylWordsR53.inverter,
      `Feit.E6ZeroOriginalWeylWordsR53.original_c_formula,
      `Feit.E6ZeroOriginalWeylWordsR53.original_c_six,
      `Feit.E6ZeroOriginalWeylWordsR53.original_inverter_alpha2] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroOriginalWeylWordsR53
feit_report_type Feit.E6ZeroOriginalWeylWordsR53.c
feit_report_type Feit.E6ZeroOriginalWeylWordsR53.highestRoot
feit_report_type Feit.E6ZeroOriginalWeylWordsR53.inverter
feit_report_type Feit.E6ZeroOriginalWeylWordsR53.original_c_formula
feit_report_type Feit.E6ZeroOriginalWeylWordsR53.original_c_six
feit_report_type Feit.E6ZeroOriginalWeylWordsR53.original_inverter_alpha2
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOriginalWeylWordsR53.original_c_formula
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOriginalWeylWordsR53.original_c_six
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOriginalWeylWordsR53.original_inverter_alpha2

#print Feit.E6ZeroOriginalWeylWordsR53.c
#print Feit.E6ZeroOriginalWeylWordsR53.highestRoot
#print Feit.E6ZeroOriginalWeylWordsR53.inverter
#print Feit.E6ZeroOriginalWeylWordsR53.original_c_formula
#print Feit.E6ZeroOriginalWeylWordsR53.original_c_six
#print Feit.E6ZeroOriginalWeylWordsR53.original_inverter_alpha2

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E6ZeroOriginalWeylWordsR53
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

