import Feit.AxiomGate
import Feit.E7OrderSixOriginalLowerAmbientR50

/-! New-only original order-six lower product and ambient audit. The actual
regular quotient, commuting original factors and positive Frobenius dictionary
remain precise source inputs. Limited controls do not establish applicability;
printed reports may elide, while stored expressions and modules are checked. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7OrderSixOriginalTorusQuotientR50.base,
    `Feit.E7OrderSixOriginalTorusQuotientR50.base_apply,
    `Feit.E7OrderSixOriginalTorusQuotientR50.base_injective,
    `Feit.E7OrderSixOriginalTorusQuotientR50.original_base_quotient,
    `Feit.E7OrderSixOriginalTorusQuotientR50.original_base_normal,
    `Feit.E7OrderSixOriginalTorusQuotientR50.original_base_supplement,
    `Feit.E7OrderSixOriginalTorusQuotientR50.original_base_scalar,
    `Feit.E7OrderSixOriginalLowerAmbientR50.fieldEquiv,
    `Feit.E7OrderSixOriginalLowerAmbientR50.fieldEquiv_generator,
    `Feit.E7OrderSixOriginalLowerAmbientR50.original_base_field,
    `Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap,
    `Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap_left,
    `Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap_right,
    `Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap_inl,
    `Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap_inr,
    `Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap_generator,
    `Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap_injective,
    `Feit.E7OrderSixOriginalLowerAmbientR50.original_normal_copy,
    `Feit.E7OrderSixOriginalLowerAmbientR50.original_lower_normal,
    `Feit.E7OrderSixOriginalLowerAmbientR50.original_lower_supplement,
    `Feit.E7OrderSixOriginalLowerAmbientR50.original_lower_scalar] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalTorusQuotientR50
feit_assert_module_axioms Feit.E7OrderSixOriginalLowerAmbientR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalTorusQuotientR50.base_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalTorusQuotientR50.original_base_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalTorusQuotientR50.original_base_supplement
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerAmbientR50.original_normal_copy
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerAmbientR50.original_lower_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerAmbientR50.original_lower_supplement
feit_report_type Feit.E7OrderSixOriginalTorusQuotientR50.base_injective
feit_report_type Feit.E7OrderSixOriginalTorusQuotientR50.original_base_normal
feit_report_type Feit.E7OrderSixOriginalTorusQuotientR50.original_base_supplement
feit_report_type Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap_injective
feit_report_type Feit.E7OrderSixOriginalLowerAmbientR50.original_normal_copy
feit_report_type Feit.E7OrderSixOriginalLowerAmbientR50.original_lower_normal
feit_report_type Feit.E7OrderSixOriginalLowerAmbientR50.original_lower_supplement
#print Feit.E7OrderSixOriginalLowerAmbientR50.fieldEquiv
#print Feit.E7OrderSixOriginalLowerAmbientR50.lowerMap

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderSixOriginalTorusQuotientR50, `Feit.E7OrderSixOriginalLowerAmbientR50] do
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
