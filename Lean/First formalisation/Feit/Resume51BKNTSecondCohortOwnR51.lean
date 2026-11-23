import Feit.AxiomGate
import Feit.BKNTFiniteCoefficientsR51
import Feit.BKNTOriginalReturnCochainR51
import Feit.BKNTOriginalCentralScalarR51
import Feit.BKNTOriginalComplexReturnR51
import Feit.BKNTRestrictedCentralScalarR51
import Feit.BKNTLowerInertiaCoordinatesR51

/-! First audit of the second six actual BKNT finite-coefficient, same-cochain,
central-scalar and lower-inertia modules. No previously passed audit is repeated.
The full certificate-to-source conversion and final finite-cover and same-cochain
intertwiner assembly remain outside this audit. Controls are necessary direct-conclusion
checks, not claims of complete hypothesis independence. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.BKNTFiniteCoefficientsR51.Quotient,
      `Feit.BKNTFiniteCoefficientsR51.complexFactor,
      `Feit.BKNTFiniteCoefficientsR51.complexFactor_finiteOrder,
      `Feit.BKNTFiniteCoefficientsR51.exponent,
      `Feit.BKNTFiniteCoefficientsR51.exponent_pos,
      `Feit.BKNTFiniteCoefficientsR51.Coefficients,
      `Feit.BKNTFiniteCoefficientsR51.coefficients_finite,
      `Feit.BKNTFiniteCoefficientsR51.original_factor_mem,
      `Feit.BKNTFiniteCoefficientsR51.finiteFactor,
      `Feit.BKNTFiniteCoefficientsR51.coefficientInclusion,
      `Feit.BKNTFiniteCoefficientsR51.finiteFactor_apply,
      `Feit.BKNTOriginalReturnCochainR51.Quotient,
      `Feit.BKNTOriginalReturnCochainR51.quotientCochain,
      `Feit.BKNTOriginalReturnCochainR51.quotientCochain_apply,
      `Feit.BKNTOriginalReturnCochainR51.quotientCochain_one,
      `Feit.BKNTOriginalReturnCochainR51.mappedFactor,
      `Feit.BKNTOriginalReturnCochainR51.mappedFactor_finiteOrder,
      `Feit.BKNTOriginalReturnCochainR51.mapped_hasMatrixFactor,
      `Feit.BKNTOriginalReturnCochainR51.original_same_cyclotomic_cochain,
      `Feit.BKNTOriginalCentralScalarR51.original_same_central_scalar,
      `Feit.BKNTOriginalComplexReturnR51.original_common_complex_return,
      `Feit.BKNTRestrictedCentralScalarR51.originalCentralizer,
      `Feit.BKNTRestrictedCentralScalarR51.commonScalar,
      `Feit.BKNTRestrictedCentralScalarR51.upper_scalar,
      `Feit.BKNTRestrictedCentralScalarR51.lower_scalar,
      `Feit.BKNTLowerInertiaCoordinatesR51.lowerToUpper,
      `Feit.BKNTLowerInertiaCoordinatesR51.lowerEquiv,
      `Feit.BKNTLowerInertiaCoordinatesR51.lowerToUpper_val,
      `Feit.BKNTLowerInertiaCoordinatesR51.lowerEquiv_normal,
      `Feit.BKNTLowerInertiaCoordinatesR51.lowerEquiv_symm_val] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.BKNTFiniteCoefficientsR51
feit_assert_module_axioms Feit.BKNTOriginalReturnCochainR51
feit_assert_module_axioms Feit.BKNTOriginalCentralScalarR51
feit_assert_module_axioms Feit.BKNTOriginalComplexReturnR51
feit_assert_module_axioms Feit.BKNTRestrictedCentralScalarR51
feit_assert_module_axioms Feit.BKNTLowerInertiaCoordinatesR51
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTFiniteCoefficientsR51.original_factor_mem
feit_report_type Feit.BKNTFiniteCoefficientsR51.original_factor_mem
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTFiniteCoefficientsR51.finiteFactor_apply
feit_report_type Feit.BKNTFiniteCoefficientsR51.finiteFactor_apply
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalReturnCochainR51.quotientCochain_apply
feit_report_type Feit.BKNTOriginalReturnCochainR51.quotientCochain_apply
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalReturnCochainR51.original_same_cyclotomic_cochain
feit_report_type Feit.BKNTOriginalReturnCochainR51.original_same_cyclotomic_cochain
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalCentralScalarR51.original_same_central_scalar
feit_report_type Feit.BKNTOriginalCentralScalarR51.original_same_central_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalComplexReturnR51.original_common_complex_return
feit_report_type Feit.BKNTOriginalComplexReturnR51.original_common_complex_return
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTRestrictedCentralScalarR51.upper_scalar
feit_report_type Feit.BKNTRestrictedCentralScalarR51.upper_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTRestrictedCentralScalarR51.lower_scalar
feit_report_type Feit.BKNTRestrictedCentralScalarR51.lower_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTLowerInertiaCoordinatesR51.lowerEquiv_normal
feit_report_type Feit.BKNTLowerInertiaCoordinatesR51.lowerEquiv_normal

#print Feit.BKNTFiniteCoefficientsR51.finiteFactor
#print Feit.BKNTOriginalReturnCochainR51.quotientCochain
#print Feit.BKNTRestrictedCentralScalarR51.commonScalar

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.BKNTFiniteCoefficientsR51, `Feit.BKNTOriginalReturnCochainR51, `Feit.BKNTOriginalCentralScalarR51, `Feit.BKNTOriginalComplexReturnR51, `Feit.BKNTRestrictedCentralScalarR51, `Feit.BKNTLowerInertiaCoordinatesR51] do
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
