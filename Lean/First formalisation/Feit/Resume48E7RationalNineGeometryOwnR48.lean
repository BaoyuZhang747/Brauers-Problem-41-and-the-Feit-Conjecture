import Feit.AxiomGate
import Feit.E7OrderSixOriginalFixedConductorR48
import Feit.E7OrderSixOriginalRationalQuotientR48
import Feit.E7OrderSixRationalFieldActionR48
import Feit.E7OrderSixOriginalRationalFieldR48
import Feit.E7OrderSixRealParentOriginalPairR48
import Feit.E7OrderSixOriginalRealGeometryR48
import Feit.E7OrderSixOriginalFixedNineR48

/-! Seven new rational-nine quotient/field/real-parent geometry modules only.
Eleven selected serialized values and eleven limited direct controls; seven module
gates/inventories and seven qualified20k type reports. Same-family fixed-nine full endpoint is included; exchanged mixed-factor
branch and exact original source applicability remain separate. Printed
elisions are explicitly qualified; no old proof or audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7OrderSixOriginalFixedConductorR48.exists_original_fixed_parent_extension,
    `Feit.E7OrderSixOriginalRationalQuotientR48.original_parent_central_trivial,
    `Feit.E7OrderSixOriginalRationalQuotientR48.original_cover_central_trivial,
    `Feit.E7OrderSixOriginalRationalQuotientR48.original_rational_nine_quotients,
    `Feit.E7OrderSixRationalFieldActionR48.original_field_quotient_twist,
    `Feit.E7OrderSixRationalFieldActionR48.original_normal_field_invariant,
    `Feit.E7OrderSixRationalFieldActionR48.original_parent_field_fixed,
    `Feit.E7OrderSixOriginalRationalFieldR48.original_rational_nine_fields,
    `Feit.E7OrderSixRealParentOriginalPairR48.exists_original_cover_pair,
    `Feit.E7OrderSixOriginalRealGeometryR48.exists_original_real_cover_pair,
    `Feit.E7OrderSixOriginalFixedNineR48.original_fixed_nine_full_stabilizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
feit_assert_module_axioms Feit.E7OrderSixOriginalFixedConductorR48
feit_assert_module_axioms Feit.E7OrderSixOriginalRationalQuotientR48
feit_assert_module_axioms Feit.E7OrderSixRationalFieldActionR48
feit_assert_module_axioms Feit.E7OrderSixOriginalRationalFieldR48
feit_assert_module_axioms Feit.E7OrderSixRealParentOriginalPairR48
feit_assert_module_axioms Feit.E7OrderSixOriginalRealGeometryR48
feit_assert_module_axioms Feit.E7OrderSixOriginalFixedNineR48
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFixedConductorR48.exists_original_fixed_parent_extension
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRationalQuotientR48.original_parent_central_trivial
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRationalQuotientR48.original_cover_central_trivial
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRationalQuotientR48.original_rational_nine_quotients
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRationalFieldActionR48.original_field_quotient_twist
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRationalFieldActionR48.original_normal_field_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRationalFieldActionR48.original_parent_field_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRationalFieldR48.original_rational_nine_fields
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixRealParentOriginalPairR48.exists_original_cover_pair
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRealGeometryR48.exists_original_real_cover_pair
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFixedNineR48.original_fixed_nine_full_stabilizer
feit_report_type Feit.E7OrderSixOriginalFixedConductorR48.exists_original_fixed_parent_extension
feit_report_type Feit.E7OrderSixOriginalRationalQuotientR48.original_rational_nine_quotients
feit_report_type Feit.E7OrderSixRationalFieldActionR48.original_parent_field_fixed
feit_report_type Feit.E7OrderSixOriginalRationalFieldR48.original_rational_nine_fields
feit_report_type Feit.E7OrderSixRealParentOriginalPairR48.exists_original_cover_pair
feit_report_type Feit.E7OrderSixOriginalRealGeometryR48.exists_original_real_cover_pair
feit_report_type Feit.E7OrderSixOriginalFixedNineR48.original_fixed_nine_full_stabilizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E7OrderSixOriginalFixedConductorR48,
    `Feit.E7OrderSixOriginalRationalQuotientR48,
    `Feit.E7OrderSixRationalFieldActionR48,
    `Feit.E7OrderSixOriginalRationalFieldR48,
    `Feit.E7OrderSixRealParentOriginalPairR48,
    `Feit.E7OrderSixOriginalRealGeometryR48,
    `Feit.E7OrderSixOriginalFixedNineR48] do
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
