import Feit.AxiomGate
import Feit.B3UnitaryQuadraticFieldChoiceR44
import Feit.B3UnitaryOriginalFieldR44
import Feit.B3UnitaryOddExtensionR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Seven new-only unitary source/case declarations. Printed types may abbreviate
deep terms; structural checks inspect serialized expressions. This adds no
source-applicability or whole-family credit. -/

run_cmd do
  for declaration in #[`Feit.B3UnitaryQuadraticFieldChoiceR44.value_mem_cyclotomic_order, `Feit.B3UnitaryQuadraticFieldChoiceR44.irrational_value_generates, `Feit.B3UnitaryQuadraticFieldChoiceR44.conductor_ne_of_no_element_order, `Feit.B3UnitaryQuadraticFieldChoiceR44.proper_divisor_eight_prime, `Feit.B3UnitaryQuadraticFieldChoiceR44.field_choice, `Feit.B3UnitaryOriginalFieldR44.original_realization, `Feit.B3UnitaryOddExtensionR44.original_matched_cases] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3UnitaryQuadraticFieldChoiceR44
feit_assert_module_axioms Feit.B3UnitaryOriginalFieldR44
feit_assert_module_axioms Feit.B3UnitaryOddExtensionR44

feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryQuadraticFieldChoiceR44.value_mem_cyclotomic_order
feit_report_type Feit.B3UnitaryQuadraticFieldChoiceR44.value_mem_cyclotomic_order
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryQuadraticFieldChoiceR44.irrational_value_generates
feit_report_type Feit.B3UnitaryQuadraticFieldChoiceR44.irrational_value_generates
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryQuadraticFieldChoiceR44.conductor_ne_of_no_element_order
feit_report_type Feit.B3UnitaryQuadraticFieldChoiceR44.conductor_ne_of_no_element_order
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryQuadraticFieldChoiceR44.proper_divisor_eight_prime
feit_report_type Feit.B3UnitaryQuadraticFieldChoiceR44.proper_divisor_eight_prime
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryQuadraticFieldChoiceR44.field_choice
feit_report_type Feit.B3UnitaryQuadraticFieldChoiceR44.field_choice
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryOriginalFieldR44.original_realization
feit_report_type Feit.B3UnitaryOriginalFieldR44.original_realization
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryOddExtensionR44.original_matched_cases
feit_report_type Feit.B3UnitaryOddExtensionR44.original_matched_cases

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3UnitaryQuadraticFieldChoiceR44, `Feit.B3UnitaryOriginalFieldR44, `Feit.B3UnitaryOddExtensionR44] do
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
