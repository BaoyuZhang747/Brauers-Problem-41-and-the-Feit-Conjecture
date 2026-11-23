import Feit.AxiomGate
import Feit.BKNTOrdinaryActorR51
import Feit.BKNTOrdinaryInertiaR51
import Feit.BKNTQuotientFactorR51
import Feit.BKNTOriginalAmbientR51
import Feit.BKNTRestrictedGeometryR51
import Feit.BKNTOriginalGeometryR51

/-! First audit of the six actual original BKNT actor, ordinary inertia,
quotient-factor and geometry modules. No previously passed audit is repeated.
The full certificate-to-source conversion and separate return/finite-coefficient
modules remain outside this audit. Controls are necessary direct-conclusion
checks, not claims of complete hypothesis independence. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.BKNTOrdinaryActorR51.autJointFix_one_iff,
      `Feit.BKNTOrdinaryActorR51.ordinaryAutomorphisms,
      `Feit.BKNTOrdinaryActorR51.ordinary_le_orbit,
      `Feit.BKNTOrdinaryActorR51.subgroup_factor,
      `Feit.BKNTOrdinaryActorR51.ordinary_factor,
      `Feit.BKNTOrdinaryActorR51.ordinary_fixes_lower,
      `Feit.BKNTOrdinaryActorR51.fixes_fields_iff,
      `Feit.BKNTOrdinaryInertiaR51.inertia,
      `Feit.BKNTOrdinaryInertiaR51.mem_inertia_iff,
      `Feit.BKNTOrdinaryInertiaR51.normal_le_inertia,
      `Feit.BKNTOrdinaryInertiaR51.centralizer_le_inertia,
      `Feit.BKNTOrdinaryInertiaR51.original_product,
      `Feit.BKNTOrdinaryInertiaR51.factor,
      `Feit.BKNTOrdinaryInertiaR51.hasMatrixFactor,
      `Feit.BKNTOrdinaryInertiaR51.factor_normalized,
      `Feit.BKNTOrdinaryInertiaR51.factor_cocycle,
      `Feit.BKNTOrdinaryInertiaR51.normalizedFactor,
      `Feit.BKNTOrdinaryInertiaR51.normalizedFactor_root,
      `Feit.BKNTQuotientFactorR51.first_normal,
      `Feit.BKNTQuotientFactorR51.second_normal,
      `Feit.BKNTQuotientFactorR51.value_eq_of_quotient_eq,
      `Feit.BKNTQuotientFactorR51.representative,
      `Feit.BKNTQuotientFactorR51.representative_spec,
      `Feit.BKNTQuotientFactorR51.quotientValue,
      `Feit.BKNTQuotientFactorR51.quotientValue_apply,
      `Feit.BKNTQuotientFactorR51.quotientFactor,
      `Feit.BKNTQuotientFactorR51.normal,
      `Feit.BKNTQuotientFactorR51.original_factor_normal_left,
      `Feit.BKNTQuotientFactorR51.original_factor_normal_right,
      `Feit.BKNTQuotientFactorR51.originalQuotientFactor,
      `Feit.BKNTQuotientFactorR51.originalQuotientFactor_apply,
      `Feit.BKNTQuotientFactorR51.originalQuotientFactor_root,
      `Feit.BKNTOriginalAmbientR51.ambientAction,
      `Feit.BKNTOriginalAmbientR51.ambientAction_apply,
      `Feit.BKNTOriginalAmbientR51.normalCharacter,
      `Feit.BKNTOriginalAmbientR51.ordinaryAmbient,
      `Feit.BKNTOriginalAmbientR51.mem_ordinaryAmbient,
      `Feit.BKNTOriginalAmbientR51.originalAction,
      `Feit.BKNTOriginalAmbientR51.originalAction_range,
      `Feit.BKNTRestrictedGeometryR51.normal,
      `Feit.BKNTRestrictedGeometryR51.lower,
      `Feit.BKNTRestrictedGeometryR51.normalEquiv,
      `Feit.BKNTRestrictedGeometryR51.intersectionEquiv,
      `Feit.BKNTRestrictedGeometryR51.normal_sup_lower,
      `Feit.BKNTRestrictedGeometryR51.centralizer_le_lower,
      `Feit.BKNTRestrictedGeometryR51.intersection_lt,
      `Feit.BKNTRestrictedGeometryR51.normalCharacter,
      `Feit.BKNTRestrictedGeometryR51.lowerCharacter,
      `Feit.BKNTRestrictedGeometryR51.normalCharacter_affords,
      `Feit.BKNTRestrictedGeometryR51.lowerCharacter_affords,
      `Feit.BKNTOriginalGeometryR51.original_intersection_lt,
      `Feit.BKNTOriginalGeometryR51.normalCharacter,
      `Feit.BKNTOriginalGeometryR51.ordinaryAmbient,
      `Feit.BKNTOriginalGeometryR51.ordinaryNormal,
      `Feit.BKNTOriginalGeometryR51.ordinaryLower,
      `Feit.BKNTOriginalGeometryR51.original_geometry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.BKNTOrdinaryActorR51
feit_assert_module_axioms Feit.BKNTOrdinaryInertiaR51
feit_assert_module_axioms Feit.BKNTQuotientFactorR51
feit_assert_module_axioms Feit.BKNTOriginalAmbientR51
feit_assert_module_axioms Feit.BKNTRestrictedGeometryR51
feit_assert_module_axioms Feit.BKNTOriginalGeometryR51
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOrdinaryActorR51.ordinary_factor
feit_report_type Feit.BKNTOrdinaryActorR51.ordinary_factor
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOrdinaryActorR51.fixes_fields_iff
feit_report_type Feit.BKNTOrdinaryActorR51.fixes_fields_iff
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOrdinaryInertiaR51.original_product
feit_report_type Feit.BKNTOrdinaryInertiaR51.original_product
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOrdinaryInertiaR51.factor_cocycle
feit_report_type Feit.BKNTOrdinaryInertiaR51.factor_cocycle
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTQuotientFactorR51.originalQuotientFactor_apply
feit_report_type Feit.BKNTQuotientFactorR51.originalQuotientFactor_apply
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTQuotientFactorR51.originalQuotientFactor_root
feit_report_type Feit.BKNTQuotientFactorR51.originalQuotientFactor_root
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalAmbientR51.originalAction_range
feit_report_type Feit.BKNTOriginalAmbientR51.originalAction_range
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTRestrictedGeometryR51.normal_sup_lower
feit_report_type Feit.BKNTRestrictedGeometryR51.normal_sup_lower
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTRestrictedGeometryR51.centralizer_le_lower
feit_report_type Feit.BKNTRestrictedGeometryR51.centralizer_le_lower
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalGeometryR51.original_intersection_lt
feit_report_type Feit.BKNTOriginalGeometryR51.original_intersection_lt
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalGeometryR51.original_geometry
feit_report_type Feit.BKNTOriginalGeometryR51.original_geometry

#print Feit.BKNTOrdinaryInertiaR51.inertia
#print Feit.BKNTQuotientFactorR51.originalQuotientFactor
#print Feit.BKNTOriginalAmbientR51.originalAction

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.BKNTOrdinaryActorR51, `Feit.BKNTOrdinaryInertiaR51, `Feit.BKNTQuotientFactorR51, `Feit.BKNTOriginalAmbientR51, `Feit.BKNTRestrictedGeometryR51, `Feit.BKNTOriginalGeometryR51] do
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
