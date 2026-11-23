import Feit.AxiomGate
import Feit.E8CubicOriginalTorusLangNormR51

/-! First focused audit of the original commutative-torus Lang norm join.
The exact mathematical parent must pass before installation. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalTorusLangNormR51.norm_mul,
    `Feit.E8CubicOriginalTorusLangNormR51.normHom,
    `Feit.E8CubicOriginalTorusLangNormR51.norm_surjective_on_fixed,
    `Feit.E8CubicOriginalTorusLangNormR51.norm_eq_one_iff_fixed_lang,
    `Feit.E8CubicOriginalTorusLangNormR51.equal_norm_iff_fixed_twisted_conjugate] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalTorusLangNormR51
feit_report_type Feit.E8CubicOriginalTorusLangNormR51.norm_mul
feit_report_type Feit.E8CubicOriginalTorusLangNormR51.normHom
feit_report_type Feit.E8CubicOriginalTorusLangNormR51.norm_surjective_on_fixed
feit_report_type Feit.E8CubicOriginalTorusLangNormR51.norm_eq_one_iff_fixed_lang
feit_report_type Feit.E8CubicOriginalTorusLangNormR51.equal_norm_iff_fixed_twisted_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusLangNormR51.norm_mul
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusLangNormR51.norm_surjective_on_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusLangNormR51.norm_eq_one_iff_fixed_lang
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalTorusLangNormR51.equal_norm_iff_fixed_twisted_conjugate

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalTorusLangNormR51
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing module data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
