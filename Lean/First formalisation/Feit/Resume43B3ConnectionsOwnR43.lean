import Feit.AxiomGate
import Feit.B3UnitaryFixedLowerR43
import Feit.B3FaithfulNormLiftsR43
import Feit.B3FixedTorusLangLiftsR43

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Exact serialized-source, own declaration, type and standard-axiom checks
for the new B3 connections only. No old proof or full-manuscript replay.
The source/geometry and full-family scope qualifications are separate. -/

run_cmd do
  for declaration in #[`Feit.B3UnitaryFixedLowerR43.complement_power_one, `Feit.B3UnitaryFixedLowerR43.complement_power_mem, `Feit.B3UnitaryFixedLowerR43.line_power_one, `Feit.B3UnitaryFixedLowerR43.extension, `Feit.B3UnitaryFixedLowerR43.extension_subgroup, `Feit.B3UnitaryFixedLowerR43.extension_generator, `Feit.B3UnitaryFixedLowerR43.extension_field, `Feit.B3UnitaryFixedLowerR43.lower_intersection, `Feit.B3UnitaryFixedLowerR43.lower_cover, `Feit.B3UnitaryFixedLowerR43.normalEquiv, `Feit.B3UnitaryFixedLowerR43.alpha, `Feit.B3UnitaryFixedLowerR43.alpha_field, `Feit.B3UnitaryFixedLowerR43.geometry, `Feit.B3UnitaryFixedLowerR43.fixed_returns, `Feit.B3UnitaryFixedLowerR43.matchedPair, `Feit.B3UnitaryFixedLowerR43.matchedPair_alpha_field, `Feit.B3UnitaryFixedLowerR43.exists_original_pullback, `Feit.B3FaithfulNormLiftsR43.field_power_mul, `Feit.B3FaithfulNormLiftsR43.lift_power, `Feit.B3FaithfulNormLiftsR43.exists_lift, `Feit.B3FixedTorusLangLiftsR43.twistedProduct_eq_normProduct, `Feit.B3FixedTorusLangLiftsR43.exists_fixed_norm, `Feit.B3FixedTorusLangLiftsR43.fixed_power_val, `Feit.B3FixedTorusLangLiftsR43.fixed_norm_val, `Feit.B3FixedTorusLangLiftsR43.fixed_norm_surjective, `Feit.B3FixedTorusLangLiftsR43.exists_original_lift] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3UnitaryFixedLowerR43
feit_assert_module_axioms Feit.B3FaithfulNormLiftsR43
feit_assert_module_axioms Feit.B3FixedTorusLangLiftsR43

feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.complement_power_one
feit_report_type Feit.B3UnitaryFixedLowerR43.complement_power_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.complement_power_mem
feit_report_type Feit.B3UnitaryFixedLowerR43.complement_power_mem
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.line_power_one
feit_report_type Feit.B3UnitaryFixedLowerR43.line_power_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.extension
feit_report_type Feit.B3UnitaryFixedLowerR43.extension
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.extension_subgroup
feit_report_type Feit.B3UnitaryFixedLowerR43.extension_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.extension_generator
feit_report_type Feit.B3UnitaryFixedLowerR43.extension_generator
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.extension_field
feit_report_type Feit.B3UnitaryFixedLowerR43.extension_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.lower_intersection
feit_report_type Feit.B3UnitaryFixedLowerR43.lower_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.lower_cover
feit_report_type Feit.B3UnitaryFixedLowerR43.lower_cover
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.normalEquiv
feit_report_type Feit.B3UnitaryFixedLowerR43.normalEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.alpha
feit_report_type Feit.B3UnitaryFixedLowerR43.alpha
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.alpha_field
feit_report_type Feit.B3UnitaryFixedLowerR43.alpha_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.geometry
feit_report_type Feit.B3UnitaryFixedLowerR43.geometry
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.fixed_returns
feit_report_type Feit.B3UnitaryFixedLowerR43.fixed_returns
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.matchedPair
feit_report_type Feit.B3UnitaryFixedLowerR43.matchedPair
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.matchedPair_alpha_field
feit_report_type Feit.B3UnitaryFixedLowerR43.matchedPair_alpha_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFixedLowerR43.exists_original_pullback
feit_report_type Feit.B3UnitaryFixedLowerR43.exists_original_pullback
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulNormLiftsR43.field_power_mul
feit_report_type Feit.B3FaithfulNormLiftsR43.field_power_mul
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulNormLiftsR43.lift_power
feit_report_type Feit.B3FaithfulNormLiftsR43.lift_power
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulNormLiftsR43.exists_lift
feit_report_type Feit.B3FaithfulNormLiftsR43.exists_lift
feit_assert_no_direct_conclusion_hypothesis Feit.B3FixedTorusLangLiftsR43.twistedProduct_eq_normProduct
feit_report_type Feit.B3FixedTorusLangLiftsR43.twistedProduct_eq_normProduct
feit_assert_no_direct_conclusion_hypothesis Feit.B3FixedTorusLangLiftsR43.exists_fixed_norm
feit_report_type Feit.B3FixedTorusLangLiftsR43.exists_fixed_norm
feit_assert_no_direct_conclusion_hypothesis Feit.B3FixedTorusLangLiftsR43.fixed_power_val
feit_report_type Feit.B3FixedTorusLangLiftsR43.fixed_power_val
feit_assert_no_direct_conclusion_hypothesis Feit.B3FixedTorusLangLiftsR43.fixed_norm_val
feit_report_type Feit.B3FixedTorusLangLiftsR43.fixed_norm_val
feit_assert_no_direct_conclusion_hypothesis Feit.B3FixedTorusLangLiftsR43.fixed_norm_surjective
feit_report_type Feit.B3FixedTorusLangLiftsR43.fixed_norm_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.B3FixedTorusLangLiftsR43.exists_original_lift
feit_report_type Feit.B3FixedTorusLangLiftsR43.exists_original_lift

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3UnitaryFixedLowerR43, `Feit.B3FaithfulNormLiftsR43, `Feit.B3FixedTorusLangLiftsR43] do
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
