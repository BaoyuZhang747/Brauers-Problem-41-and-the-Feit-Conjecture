import Feit.AxiomGate
import Feit.E7OrderSixOriginalFaithfulFieldR50
import Feit.E7OrderSixOriginalPrimeSourceR50
import Feit.E7OrderSixOriginalFaithfulAll45R50

/-! First new-only audit of the original faithful prime/scalar factory and
its SAME-family all45 connection. Four stored theorem values, three module
gates/inventories, four limited controls and four qualified20k reports.
All three exact mathematical parents must be actual first. Original Jordan,
regular-cover, geometric E6/torus and residue/form applicability remain
separate; this audit does not itself certify a whole source application.
No previous prime, scalar, geometry, product-action or all45 audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7OrderSixOriginalFaithfulFieldR50.original_fixed_parameter_character,
    `Feit.E7OrderSixOriginalFaithfulFieldR50.original_parent_field_fixed,
    `Feit.E7OrderSixOriginalPrimeSourceR50.original_faithful_nine_from_prime_and_scalar_source,
    `Feit.E7OrderSixOriginalFaithfulAll45R50.original_faithful_all45_from_prime_and_scalar_source] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalFaithfulFieldR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFaithfulFieldR50.original_fixed_parameter_character
feit_report_type Feit.E7OrderSixOriginalFaithfulFieldR50.original_fixed_parameter_character
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFaithfulFieldR50.original_parent_field_fixed
feit_report_type Feit.E7OrderSixOriginalFaithfulFieldR50.original_parent_field_fixed
feit_assert_module_axioms Feit.E7OrderSixOriginalPrimeSourceR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalPrimeSourceR50.original_faithful_nine_from_prime_and_scalar_source
feit_report_type Feit.E7OrderSixOriginalPrimeSourceR50.original_faithful_nine_from_prime_and_scalar_source
feit_assert_module_axioms Feit.E7OrderSixOriginalFaithfulAll45R50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFaithfulAll45R50.original_faithful_all45_from_prime_and_scalar_source
feit_report_type Feit.E7OrderSixOriginalFaithfulAll45R50.original_faithful_all45_from_prime_and_scalar_source

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderSixOriginalFaithfulFieldR50,
      `Feit.E7OrderSixOriginalPrimeSourceR50,
      `Feit.E7OrderSixOriginalFaithfulAll45R50] do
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
