import Feit.AxiomGate
import Feit.E8CubicOriginalDepletionR51
import Feit.E8CubicOriginalCyclotomicSubstitutionR51

/-! First audit only of new depletion/substitution exports. Exact actual
mathematical parent receipts are required before this audit is admitted. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 5000

run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalDepletionR51.prime_one_mod_three_coprime_thirty,
    `Feit.E8CubicOriginalDepletionR51.exists_depletion,
    `Feit.E8CubicOriginalDepletionR51.exists_original_supported_part,
    `Feit.E8CubicOriginalDepletionR51.original_depletion_after_support,
    `Feit.E8CubicOriginalDepletionR51.original_exponent_dvd_t,
    `Feit.E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm,
    `Feit.E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm_dvd_prime_power] do
    let info ← getConstInfo declaration
    let some value ← pure (info.value? (allowOpaque := true))
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected expression contains placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalDepletionR51
feit_assert_module_axioms Feit.E8CubicOriginalCyclotomicSubstitutionR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalDepletionR51.prime_one_mod_three_coprime_thirty
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalDepletionR51.exists_depletion
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalDepletionR51.exists_original_supported_part
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalDepletionR51.original_depletion_after_support
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalDepletionR51.original_exponent_dvd_t
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm_dvd_prime_power
feit_report_type Feit.E8CubicOriginalDepletionR51.prime_one_mod_three_coprime_thirty
feit_report_type Feit.E8CubicOriginalDepletionR51.exists_depletion
feit_report_type Feit.E8CubicOriginalDepletionR51.exists_original_supported_part
feit_report_type Feit.E8CubicOriginalDepletionR51.original_depletion_after_support
feit_report_type Feit.E8CubicOriginalDepletionR51.original_exponent_dvd_t
feit_report_type Feit.E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm
feit_report_type Feit.E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm_dvd_prime_power

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8CubicOriginalDepletionR51,
      `Feit.E8CubicOriginalCyclotomicSubstitutionR51] do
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
