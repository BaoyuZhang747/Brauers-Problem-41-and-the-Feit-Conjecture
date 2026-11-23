import Feit.AxiomGate
import Feit.B3UnitaryOriginalQuotientR45
import Feit.B3UnitaryNoEightPrimeR45

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Five new R45 modules only. Eighteen selected serialized type/value and
limited direct-premise controls, three qualified type reports, five module
axiom gates/inventories. No prior B3 audit replay. These checks do not
certify spectral packet existence or original source applicability. -/

run_cmd do
  for declaration in #[`Feit.B3UnitaryOriginalQuotientR45.original_realization, `Feit.B3HyperbolicSpinorR45.reflection_product, `Feit.B3HyperbolicSpinorR45.scaling_spinor, `Feit.B3HyperbolicSpinorR45.special_spinor_one, `Feit.B3HyperbolicSpinorR45.block_spinor, `Feit.B3EighthRootNormR45.norm_minus_one, `Feit.B3EighthRootNormR45.negative_class_ne_one, `Feit.B3EighthRootNormR45.norm_class_ne_one, `Feit.B3EightPrimeCentralizerR45.commuting_exact_parts, `Feit.B3EightPrimeCentralizerR45.units_prime_power_eq_one, `Feit.B3EightPrimeCentralizerR45.residual_prime_order, `Feit.B3EightPrimeCentralizerR45.prime_not_dvd_plane_orders, `Feit.B3EightPrimeCentralizerR45.not_prime_order_in_plane_model, `Feit.B3EightPrimeCentralizerR45.scalar_residual_eq_one, `Feit.B3EightPrimeCentralizerR45.residual_identity_of_spectrum, `Feit.B3UnitaryNoEightPrimeR45.contradiction, `Feit.B3UnitaryNoEightPrimeR45.no_divisible_order, `Feit.B3UnitaryNoEightPrimeR45.no_exact_order] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3UnitaryOriginalQuotientR45
feit_assert_module_axioms Feit.B3HyperbolicSpinorR45
feit_assert_module_axioms Feit.B3EighthRootNormR45
feit_assert_module_axioms Feit.B3EightPrimeCentralizerR45
feit_assert_module_axioms Feit.B3UnitaryNoEightPrimeR45

feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryOriginalQuotientR45.original_realization
feit_assert_no_direct_conclusion_hypothesis Feit.B3HyperbolicSpinorR45.reflection_product
feit_assert_no_direct_conclusion_hypothesis Feit.B3HyperbolicSpinorR45.scaling_spinor
feit_assert_no_direct_conclusion_hypothesis Feit.B3HyperbolicSpinorR45.special_spinor_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3HyperbolicSpinorR45.block_spinor
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthRootNormR45.norm_minus_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthRootNormR45.negative_class_ne_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthRootNormR45.norm_class_ne_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3EightPrimeCentralizerR45.commuting_exact_parts
feit_assert_no_direct_conclusion_hypothesis Feit.B3EightPrimeCentralizerR45.units_prime_power_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3EightPrimeCentralizerR45.residual_prime_order
feit_assert_no_direct_conclusion_hypothesis Feit.B3EightPrimeCentralizerR45.prime_not_dvd_plane_orders
feit_assert_no_direct_conclusion_hypothesis Feit.B3EightPrimeCentralizerR45.not_prime_order_in_plane_model
feit_assert_no_direct_conclusion_hypothesis Feit.B3EightPrimeCentralizerR45.scalar_residual_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3EightPrimeCentralizerR45.residual_identity_of_spectrum
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryNoEightPrimeR45.contradiction
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryNoEightPrimeR45.no_divisible_order
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryNoEightPrimeR45.no_exact_order

feit_report_type Feit.B3UnitaryOriginalQuotientR45.original_realization
feit_report_type Feit.B3HyperbolicSpinorR45.block_spinor
feit_report_type Feit.B3UnitaryNoEightPrimeR45.no_exact_order

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3UnitaryOriginalQuotientR45, `Feit.B3HyperbolicSpinorR45, `Feit.B3EighthRootNormR45, `Feit.B3EightPrimeCentralizerR45, `Feit.B3UnitaryNoEightPrimeR45] do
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
