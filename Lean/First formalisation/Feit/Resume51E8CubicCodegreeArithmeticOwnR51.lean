import Feit.AxiomGate
import Feit.E8CubicCodegreeArithmeticR51

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 24000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicCodegreeArithmeticR51.a2_partition_specialization,
    `Feit.E8CubicCodegreeArithmeticR51.e6_prime_factorization,
    `Feit.E8CubicCodegreeArithmeticR51.a2_prime_factorization,
    `Feit.E8CubicCodegreeArithmeticR51.numerator_cancellation,
    `Feit.E8CubicCodegreeArithmeticR51.product_unipotent_degree,
    `Feit.E8CubicCodegreeArithmeticR51.original_division_free_codegree,
    `Feit.E8CubicCodegreeArithmeticR51.original_nat_codegree] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicCodegreeArithmeticR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicCodegreeArithmeticR51.a2_partition_specialization
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicCodegreeArithmeticR51.e6_prime_factorization
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicCodegreeArithmeticR51.a2_prime_factorization
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicCodegreeArithmeticR51.numerator_cancellation
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicCodegreeArithmeticR51.product_unipotent_degree
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicCodegreeArithmeticR51.original_division_free_codegree
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicCodegreeArithmeticR51.original_nat_codegree
feit_report_type Feit.E8CubicCodegreeArithmeticR51.a2_partition_specialization
feit_report_type Feit.E8CubicCodegreeArithmeticR51.e6_prime_factorization
feit_report_type Feit.E8CubicCodegreeArithmeticR51.a2_prime_factorization
feit_report_type Feit.E8CubicCodegreeArithmeticR51.numerator_cancellation
feit_report_type Feit.E8CubicCodegreeArithmeticR51.product_unipotent_degree
feit_report_type Feit.E8CubicCodegreeArithmeticR51.original_division_free_codegree
feit_report_type Feit.E8CubicCodegreeArithmeticR51.original_nat_codegree

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicCodegreeArithmeticR51
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing module data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | _ => "definition"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
