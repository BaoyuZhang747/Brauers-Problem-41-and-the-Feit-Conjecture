import Feit.AxiomGate
import Feit.B3LinearOriginalKappaR50
import Feit.B3LinearOriginalTorusCorrectionsR50
import Feit.B3LinearOriginalLineSourceR50
import Feit.B3LinearOriginalWeylLineR50
import Feit.B3LinearOriginalRootLengthsR50

/-! New-only original torus/line/finite-Weyl application audit. 38 selected values,
26 limited direct controls, five exact modules. Definitions are structural
only. All five mathematical parents must pass before admission; precise
original matrix/root/normalizer source applicability remains separate.
Type reports are bounded at 20k steps and may elide terms. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3LinearOriginalKappaR50.original_kappa_four, `Feit.B3LinearOriginalKappaR50.original_square_kappa_square, `Feit.B3LinearOriginalKappaR50.original_nonsquare_kappa_square, `Feit.B3LinearOriginalKappaR50.original_square_kappa_odd_power, `Feit.B3LinearOriginalTorusCorrectionsR50.permutationCorrection, `Feit.B3LinearOriginalTorusCorrectionsR50.inversePermutationCorrection, `Feit.B3LinearOriginalTorusCorrectionsR50.permutation_product, `Feit.B3LinearOriginalTorusCorrectionsR50.inverse_permutation_product, `Feit.B3LinearOriginalTorusCorrectionsR50.permutation_inverse_product, `Feit.B3LinearOriginalTorusCorrectionsR50.inverse_permutation_inverse_product, `Feit.B3LinearOriginalLineSourceR50.original_correction_values, `Feit.B3LinearOriginalLineSourceR50.original_diagonal_line, `Feit.B3LinearOriginalLineSourceR50.original_positive_field_line, `Feit.B3LinearOriginalWeylLineR50.invertCoordinates, `Feit.B3LinearOriginalWeylLineR50.lineInvariant, `Feit.B3LinearOriginalWeylLineR50.partial_inversion_not_fixed, `Feit.B3LinearOriginalWeylLineR50.original_sign_patterns, `Feit.B3LinearOriginalWeylLineR50.original_signed_permutation_stabilizer, `Feit.B3LinearOriginalWeylLineR50.original_square_product_rational, `Feit.B3LinearOriginalWeylLineR50.uniform_signed_permutation_card, `Feit.B3LinearOriginalWeylLineR50.splitLine, `Feit.B3LinearOriginalWeylLineR50.splitLine_base, `Feit.B3LinearOriginalWeylLineR50.splitLine_section, `Feit.B3LinearOriginalWeylLineR50.original_section_cocycle, `Feit.B3LinearOriginalWeylLineR50.original_inflated_section_cocycle, `Feit.B3LinearOriginalRootLengthsR50.RootVector, `Feit.B3LinearOriginalRootLengthsR50.positiveRoot, `Feit.B3LinearOriginalRootLengthsR50.negative, `Feit.B3LinearOriginalRootLengthsR50.r, `Feit.B3LinearOriginalRootLengthsR50.s1, `Feit.B3LinearOriginalRootLengthsR50.s2, `Feit.B3LinearOriginalRootLengthsR50.negativeCount, `Feit.B3LinearOriginalRootLengthsR50.original_positive_root_injective, `Feit.B3LinearOriginalRootLengthsR50.original_positive_root_sign, `Feit.B3LinearOriginalRootLengthsR50.original_r_involution, `Feit.B3LinearOriginalRootLengthsR50.original_r_s1, `Feit.B3LinearOriginalRootLengthsR50.original_r_s2, `Feit.B3LinearOriginalRootLengthsR50.original_HL_length_data] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3LinearOriginalKappaR50
feit_assert_module_axioms Feit.B3LinearOriginalTorusCorrectionsR50
feit_assert_module_axioms Feit.B3LinearOriginalLineSourceR50
feit_assert_module_axioms Feit.B3LinearOriginalWeylLineR50
feit_assert_module_axioms Feit.B3LinearOriginalRootLengthsR50

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalKappaR50.original_kappa_four
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalKappaR50.original_square_kappa_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalKappaR50.original_nonsquare_kappa_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalKappaR50.original_square_kappa_odd_power
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalTorusCorrectionsR50.permutation_product
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalTorusCorrectionsR50.inverse_permutation_product
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalTorusCorrectionsR50.permutation_inverse_product
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalTorusCorrectionsR50.inverse_permutation_inverse_product
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalLineSourceR50.original_correction_values
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalLineSourceR50.original_diagonal_line
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalLineSourceR50.original_positive_field_line
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWeylLineR50.partial_inversion_not_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWeylLineR50.original_sign_patterns
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWeylLineR50.original_signed_permutation_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWeylLineR50.original_square_product_rational
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWeylLineR50.uniform_signed_permutation_card
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWeylLineR50.splitLine_base
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWeylLineR50.splitLine_section
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWeylLineR50.original_section_cocycle
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalWeylLineR50.original_inflated_section_cocycle
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRootLengthsR50.original_positive_root_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRootLengthsR50.original_positive_root_sign
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRootLengthsR50.original_r_involution
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRootLengthsR50.original_r_s1
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRootLengthsR50.original_r_s2
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRootLengthsR50.original_HL_length_data

feit_report_type Feit.B3LinearOriginalKappaR50.original_square_kappa_odd_power
feit_report_type Feit.B3LinearOriginalTorusCorrectionsR50.inverse_permutation_inverse_product
feit_report_type Feit.B3LinearOriginalLineSourceR50.original_correction_values
feit_report_type Feit.B3LinearOriginalWeylLineR50.original_signed_permutation_stabilizer
feit_report_type Feit.B3LinearOriginalRootLengthsR50.original_HL_length_data

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearOriginalKappaR50, `Feit.B3LinearOriginalTorusCorrectionsR50, `Feit.B3LinearOriginalLineSourceR50, `Feit.B3LinearOriginalWeylLineR50, `Feit.B3LinearOriginalRootLengthsR50] do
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
