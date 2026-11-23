import Feit.AxiomGate
import Feit.E8CubicOriginalFiniteInertiaR51
import Feit.E8CubicOriginalFiniteBrauerReturnR51
import Feit.E8CubicOriginalFinitePowerBrauerR51
import Feit.E8CubicOriginalDefectZeroReductionR51
import Feit.E8CubicOriginalBrauerSupportR51

/-! First new-only audit of the finite root interface, actual defect-zero
reduction consequences and original Brauer support contradiction. Earlier
all-roots restriction/Brauer audits are reused without replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.FiniteCyclotomicRealisation.coefficientRestriction_mem_inertia_of_finite_roots,
      `Feit.E8CubicOriginalFiniteBrauerReturnR51.original_return_cube_of_fixed_alpha,
      `Feit.E8CubicOriginalFiniteBrauerReturnR51.original_finite_inertia_return_trivial,
      `Feit.E8CubicOriginalFinitePowerBrauerR51.original_residual_trivial_via_finite_power_restriction,
      `Feit.E8CubicOriginalDefectZeroReductionR51.original_normal_conjugate,
      `Feit.E8CubicOriginalDefectZeroReductionR51.original_simple_coefficient,
      `Feit.E8CubicOriginalDefectZeroReductionR51.original_defect_zero_factorization,
      `Feit.E8CubicOriginalBrauerSupportR51.original_support_prime_divides_codegree] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalFiniteInertiaR51
feit_assert_module_axioms Feit.E8CubicOriginalFiniteBrauerReturnR51
feit_assert_module_axioms Feit.E8CubicOriginalFinitePowerBrauerR51
feit_assert_module_axioms Feit.E8CubicOriginalDefectZeroReductionR51
feit_assert_module_axioms Feit.E8CubicOriginalBrauerSupportR51
feit_assert_no_direct_conclusion_hypothesis Feit.FiniteCyclotomicRealisation.coefficientRestriction_mem_inertia_of_finite_roots
feit_report_type Feit.FiniteCyclotomicRealisation.coefficientRestriction_mem_inertia_of_finite_roots
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalFiniteBrauerReturnR51.original_return_cube_of_fixed_alpha
feit_report_type Feit.E8CubicOriginalFiniteBrauerReturnR51.original_return_cube_of_fixed_alpha
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalFiniteBrauerReturnR51.original_finite_inertia_return_trivial
feit_report_type Feit.E8CubicOriginalFiniteBrauerReturnR51.original_finite_inertia_return_trivial
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalFinitePowerBrauerR51.original_residual_trivial_via_finite_power_restriction
feit_report_type Feit.E8CubicOriginalFinitePowerBrauerR51.original_residual_trivial_via_finite_power_restriction
feit_report_type Feit.E8CubicOriginalDefectZeroReductionR51.original_normal_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalDefectZeroReductionR51.original_simple_coefficient
feit_report_type Feit.E8CubicOriginalDefectZeroReductionR51.original_simple_coefficient
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalDefectZeroReductionR51.original_defect_zero_factorization
feit_report_type Feit.E8CubicOriginalDefectZeroReductionR51.original_defect_zero_factorization
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalBrauerSupportR51.original_support_prime_divides_codegree
feit_report_type Feit.E8CubicOriginalBrauerSupportR51.original_support_prime_divides_codegree

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8CubicOriginalFiniteInertiaR51,
      `Feit.E8CubicOriginalFiniteBrauerReturnR51,
      `Feit.E8CubicOriginalFinitePowerBrauerR51,
      `Feit.E8CubicOriginalDefectZeroReductionR51,
      `Feit.E8CubicOriginalBrauerSupportR51] do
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
