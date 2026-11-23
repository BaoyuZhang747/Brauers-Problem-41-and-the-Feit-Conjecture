import Feit.AxiomGate
import Feit.E8CubicOriginalThirtyPrimeR51
import Feit.E8CubicOriginalCyclotomicPrimeDivisorR51

/-! First new-only audit of original thirty-prime and literal cyclotomic adapter.
Exact actual mathematical parents are mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 5000

run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalThirtyPrimeR51.prime_one_mod_thirty_of_order_relation,
    `Feit.E8CubicOriginalThirtyPrimeR51.original_order_preserved,
    `Feit.E8CubicOriginalThirtyPrimeR51.original_cyclotomic_depletion,
    `Feit.E8CubicOriginalCyclotomicPrimeDivisorR51.prime_divisor_order_relation,
    `Feit.E8CubicOriginalCyclotomicPrimeDivisorR51.original_depletion] do
    let info ← getConstInfo declaration
    let some value ← pure (info.value? (allowOpaque := true))
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected expression contains placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalThirtyPrimeR51
feit_assert_module_axioms Feit.E8CubicOriginalCyclotomicPrimeDivisorR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalThirtyPrimeR51.prime_one_mod_thirty_of_order_relation
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalThirtyPrimeR51.original_order_preserved
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalThirtyPrimeR51.original_cyclotomic_depletion
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCyclotomicPrimeDivisorR51.prime_divisor_order_relation
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCyclotomicPrimeDivisorR51.original_depletion
feit_report_type Feit.E8CubicOriginalThirtyPrimeR51.prime_one_mod_thirty_of_order_relation
feit_report_type Feit.E8CubicOriginalThirtyPrimeR51.original_order_preserved
feit_report_type Feit.E8CubicOriginalThirtyPrimeR51.original_cyclotomic_depletion
feit_report_type Feit.E8CubicOriginalCyclotomicPrimeDivisorR51.prime_divisor_order_relation
feit_report_type Feit.E8CubicOriginalCyclotomicPrimeDivisorR51.original_depletion

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8CubicOriginalThirtyPrimeR51,
      `Feit.E8CubicOriginalCyclotomicPrimeDivisorR51] do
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
