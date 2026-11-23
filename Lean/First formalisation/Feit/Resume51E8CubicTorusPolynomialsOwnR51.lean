import Feit.AxiomGate
import Feit.E8CubicOriginalTorusPolynomialsR51

/-! First new-only audit of the original joint-torus polynomial deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalTorusPolynomialsR51.original_cyclotomic_nine,
    `Feit.E8CubicOriginalTorusPolynomialsR51.original_cyclotomic_ten,
    `Feit.E8CubicOriginalTorusPolynomialsR51.original_negative_a4_polynomial,
    `Feit.E8CubicOriginalTorusPolynomialsR51.original_signed_d8_polynomial,
    `Feit.E8CubicOriginalTorusPolynomialsR51.original_three_divides_factors,
    `Feit.E8CubicOriginalTorusPolynomialsR51.original_seven_divides_fourteen,
    `Feit.E8CubicOriginalTorusPolynomialsR51.original_higher_index_rank_eight,
    `Feit.E8CubicOriginalTorusPolynomialsR51.original_distinct_large_factors] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalTorusPolynomialsR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusPolynomialsR51.original_cyclotomic_nine
feit_report_type Feit.E8CubicOriginalTorusPolynomialsR51.original_cyclotomic_nine
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusPolynomialsR51.original_cyclotomic_ten
feit_report_type Feit.E8CubicOriginalTorusPolynomialsR51.original_cyclotomic_ten
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusPolynomialsR51.original_negative_a4_polynomial
feit_report_type Feit.E8CubicOriginalTorusPolynomialsR51.original_negative_a4_polynomial
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusPolynomialsR51.original_signed_d8_polynomial
feit_report_type Feit.E8CubicOriginalTorusPolynomialsR51.original_signed_d8_polynomial
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusPolynomialsR51.original_three_divides_factors
feit_report_type Feit.E8CubicOriginalTorusPolynomialsR51.original_three_divides_factors
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusPolynomialsR51.original_seven_divides_fourteen
feit_report_type Feit.E8CubicOriginalTorusPolynomialsR51.original_seven_divides_fourteen
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusPolynomialsR51.original_higher_index_rank_eight
feit_report_type Feit.E8CubicOriginalTorusPolynomialsR51.original_higher_index_rank_eight
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusPolynomialsR51.original_distinct_large_factors
feit_report_type Feit.E8CubicOriginalTorusPolynomialsR51.original_distinct_large_factors

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalTorusPolynomialsR51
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
