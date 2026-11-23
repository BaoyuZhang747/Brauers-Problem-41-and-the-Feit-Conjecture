import Feit.AxiomGate
import Feit.B3LinearOriginalRankOneSignR50
import Feit.B3LinearOriginalLowerChoiceR50

/-! New-only original rank-one sign and lower-choice audit: 21 selected values, 17 limited direct controls. Structural definitions have no direct-conclusion control. Both mathematical parents actual first; exact same-model source application separate. Type report bounded at20k with possible elisions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3LinearOriginalRankOneSignR50.complementSum, `Feit.B3LinearOriginalRankOneSignR50.complementSum_apply, `Feit.B3LinearOriginalRankOneSignR50.complementSum_quadratic, `Feit.B3LinearOriginalRankOneSignR50.original_rank_one_quadratic, `Feit.B3LinearOriginalRankOneSignR50.original_representative_change, `Feit.B3LinearOriginalRankOneSignR50.corootCoordinates, `Feit.B3LinearOriginalRankOneSignR50.representativeCoordinates, `Feit.B3LinearOriginalRankOneSignR50.corootCoordinates_product, `Feit.B3LinearOriginalRankOneSignR50.representativeCoordinates_product, `Feit.B3LinearOriginalRankOneSignR50.original_coroot_kernel, `Feit.B3LinearOriginalRankOneSignR50.original_representative_scalar, `Feit.B3LinearOriginalRankOneSignR50.original_kappa_involution, `Feit.B3LinearOriginalRankOneSignR50.original_signed_quadratic, `Feit.B3LinearOriginalRankOneSignR50.original_HL_epsilon, `Feit.B3LinearOriginalRankOneSignR50.original_HL_scaled_quadratic, `Feit.B3LinearOriginalRankOneSignR50.original_HL_sign_from_raw, `Feit.B3LinearOriginalLowerChoiceR50.square_of_order_four, `Feit.B3LinearOriginalLowerChoiceR50.original_prime_field_choice, `Feit.B3LinearOriginalLowerChoiceR50.sourceEmbedding, `Feit.B3LinearOriginalLowerChoiceR50.sourceEmbedding_injective, `Feit.B3LinearOriginalLowerChoiceR50.sourceEmbedding_fixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3LinearOriginalRankOneSignR50
feit_assert_module_axioms Feit.B3LinearOriginalLowerChoiceR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.complementSum_apply
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.complementSum_quadratic
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.original_rank_one_quadratic
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.original_representative_change
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.corootCoordinates_product
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.representativeCoordinates_product
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.original_coroot_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.original_representative_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.original_kappa_involution
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.original_signed_quadratic
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.original_HL_epsilon
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.original_HL_scaled_quadratic
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalRankOneSignR50.original_HL_sign_from_raw

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalLowerChoiceR50.square_of_order_four
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalLowerChoiceR50.original_prime_field_choice
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalLowerChoiceR50.sourceEmbedding_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalLowerChoiceR50.sourceEmbedding_fixed

feit_report_type Feit.B3LinearOriginalRankOneSignR50.original_HL_sign_from_raw
feit_report_type Feit.B3LinearOriginalLowerChoiceR50.sourceEmbedding_fixed
run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearOriginalRankOneSignR50, `Feit.B3LinearOriginalLowerChoiceR50] do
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
