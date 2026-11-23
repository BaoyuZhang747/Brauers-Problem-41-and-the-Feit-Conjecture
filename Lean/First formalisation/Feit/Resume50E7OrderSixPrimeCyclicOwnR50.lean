import Feit.AxiomGate
import Feit.E7OrderSixOriginalPrimeCyclicR50

/-! New-only original prime cyclic construction and arithmetic audit.
Original prime SL3/E6 root coordinates and positive field fixation remain
precise source inputs. Limited direct controls do not establish applicability;
printed reports may elide, while stored expressions and modules are checked. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7OrderSixOriginalPrimeIndexR50.index_dvd_mixed_index,
    `Feit.E7OrderSixOriginalPrimeIndexR50.original_prime_order_dvd,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.primeMap,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.primeMap_apply,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.primeMap_injective,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.primeMap_generator,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_element_order,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.primeMap_range_le,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_field_fixed,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_normal,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_torus_commute,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.original_full_SL3_disjoint,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_torus_disjoint,
    `Feit.E7OrderSixOriginalPrimeCyclicR50.exists_original_prime_cyclic] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalPrimeIndexR50
feit_assert_module_axioms Feit.E7OrderSixOriginalPrimeCyclicR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalPrimeIndexR50.index_dvd_mixed_index
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalPrimeIndexR50.original_prime_order_dvd
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_element_order
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalPrimeCyclicR50.original_full_SL3_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_torus_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalPrimeCyclicR50.exists_original_prime_cyclic
feit_report_type Feit.E7OrderSixOriginalPrimeIndexR50.index_dvd_mixed_index
feit_report_type Feit.E7OrderSixOriginalPrimeIndexR50.original_prime_order_dvd
feit_report_type Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_element_order
feit_report_type Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_normal
feit_report_type Feit.E7OrderSixOriginalPrimeCyclicR50.original_full_SL3_disjoint
feit_report_type Feit.E7OrderSixOriginalPrimeCyclicR50.original_prime_torus_disjoint
feit_report_type Feit.E7OrderSixOriginalPrimeCyclicR50.exists_original_prime_cyclic
#print Feit.E7OrderSixOriginalPrimeCyclicR50.primeMap

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderSixOriginalPrimeIndexR50, `Feit.E7OrderSixOriginalPrimeCyclicR50] do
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
