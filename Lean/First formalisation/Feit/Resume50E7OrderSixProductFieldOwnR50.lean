import Feit.AxiomGate
import Feit.E7OrderSixOriginalProductFieldR50

/-! First new-only original scalar-Frobenius product audit. The same scalar
Frobenius and its positive-field/source order remain precise original data.
Limited controls do not prove source applicability; printed types may elide.
Serialized expressions and the complete module are checked. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7OrderSixOriginalProductFieldR50.psi,
    `Feit.E7OrderSixOriginalProductFieldR50.psi_apply,
    `Feit.E7OrderSixOriginalProductFieldR50.psiHom,
    `Feit.E7OrderSixOriginalProductFieldR50.psiHom_injective,
    `Feit.E7OrderSixOriginalProductFieldR50.original_product_order,
    `Feit.E7OrderSixOriginalProductFieldR50.original_positive_power] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalProductFieldR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalProductFieldR50.psiHom_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalProductFieldR50.original_product_order
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalProductFieldR50.original_positive_power
feit_report_type Feit.E7OrderSixOriginalProductFieldR50.psiHom_injective
feit_report_type Feit.E7OrderSixOriginalProductFieldR50.original_product_order
feit_report_type Feit.E7OrderSixOriginalProductFieldR50.original_positive_power
#print Feit.E7OrderSixOriginalProductFieldR50.psi
#print Feit.E7OrderSixOriginalProductFieldR50.psiHom

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderSixOriginalProductFieldR50] do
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
