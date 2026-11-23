import Feit.AxiomGate
import Feit.E8CubicOriginalConductorSupportR51

/-! First new-only audit of the same finite residual CRT support assembly.
Earlier scalar-cocycle, CRT and phase audits are retained without replay. Installation
requires the exact mathematical parent to have actually passed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalConductorSupportR51.principal_character_eq_one,
    `Feit.E8CubicOriginalConductorSupportR51.exists_prime_factorization,
    `Feit.E8CubicOriginalConductorSupportR51.exists_squarefree_support,
    `Feit.E8CubicOriginalConductorSupportR51.exists_original_squarefree_support] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalConductorSupportR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalConductorSupportR51.principal_character_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalConductorSupportR51.exists_prime_factorization
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalConductorSupportR51.exists_squarefree_support
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalConductorSupportR51.exists_original_squarefree_support
feit_report_type Feit.E8CubicOriginalConductorSupportR51.principal_character_eq_one
feit_report_type Feit.E8CubicOriginalConductorSupportR51.exists_prime_factorization
feit_report_type Feit.E8CubicOriginalConductorSupportR51.exists_squarefree_support
feit_report_type Feit.E8CubicOriginalConductorSupportR51.exists_original_squarefree_support

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalConductorSupportR51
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
