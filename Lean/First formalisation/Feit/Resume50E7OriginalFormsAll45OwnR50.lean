import Feit.AxiomGate
import Feit.E7OrderSixOriginalOddFieldFormsR50
import Feit.E7OrderSixOriginalFormsAll45R50

/-! First new-only audit of the odd-field form arithmetic and its exact
original all45 caller: three theorem values/limited controls/qualified20k
types, two module gates and complete inventories. All exact mathematical
parents must pass first. Earlier scalar/all45 audits are not replayed.
Original same-family/cardinality/scalar-inclusion applicability is separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E7OrderSixOriginalOddFieldFormsR50.odd_power_two_factorization,
      `Feit.E7OrderSixOriginalOddFieldFormsR50.original_form_parameters,
      `Feit.E7OrderSixOriginalFormsAll45R50.original_faithful_all45_from_original_forms] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalOddFieldFormsR50
feit_assert_module_axioms Feit.E7OrderSixOriginalFormsAll45R50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalOddFieldFormsR50.odd_power_two_factorization
feit_report_type Feit.E7OrderSixOriginalOddFieldFormsR50.odd_power_two_factorization
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalOddFieldFormsR50.original_form_parameters
feit_report_type Feit.E7OrderSixOriginalOddFieldFormsR50.original_form_parameters
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFormsAll45R50.original_faithful_all45_from_original_forms
feit_report_type Feit.E7OrderSixOriginalFormsAll45R50.original_faithful_all45_from_original_forms

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderSixOriginalOddFieldFormsR50,
      `Feit.E7OrderSixOriginalFormsAll45R50] do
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
