import Feit.AxiomGate
import Feit.E7OrderSixMovedJordanR48
import Feit.E7OrderSixMovedFieldR48
import Feit.E7OrderSixOriginalNineRestrictionsR48
import Feit.E7OrderSixOriginalNineFieldsR48
import Feit.E7OrderSixOriginalRegularGlueR48
import Feit.E7OrderSixOriginalRegularFieldR48
import Feit.E7OrderSixOriginalOddSameSpaceR48

/-! Focused new-only faithful-nine original field and upper-construction audit.
No original36/census audit replay. Source inhabitation and actual regular /
normal-field ambient identifications remain separate. RegularGlue consumes
an intermediate U; OddSameSpace constructs such U, but the final original
caller and full nine matched relation are not claimed here. Printed elisions
are qualified and direct-conclusion controls are deliberately limited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E7OrderSixMovedJordanR48.original_moved_quotient_twist,
    `Feit.E7OrderSixMovedJordanR48.original_moved_restricted_field,
    `Feit.E7OrderSixMovedJordanR48.original_moved_field_parent,
    `Feit.E7OrderSixMovedFieldR48.original_parameter_period,
    `Feit.E7OrderSixMovedFieldR48.original_moved_field_bound,
    `Feit.E7OrderSixOriginalNineRestrictionsR48.original_nine_restrictions,
    `Feit.E7OrderSixOriginalNineRestrictionsR48.original_nine_on_group,
    `Feit.E7OrderSixOriginalNineFieldsR48.original_faithful_nine_fields,
    `Feit.E7OrderSixOriginalRegularGlueR48.original_prescribed_generator_covariance,
    `Feit.E7OrderSixOriginalRegularGlueR48.original_regular_extension,
    `Feit.E7OrderSixOriginalRegularFieldR48.original_same_extension_field,
    `Feit.E7OrderSixOriginalOddSameSpaceR48.original_odd_on_same_space] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected serialized value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixMovedJordanR48
feit_assert_module_axioms Feit.E7OrderSixMovedFieldR48
feit_assert_module_axioms Feit.E7OrderSixOriginalNineRestrictionsR48
feit_assert_module_axioms Feit.E7OrderSixOriginalNineFieldsR48
feit_assert_module_axioms Feit.E7OrderSixOriginalRegularGlueR48
feit_assert_module_axioms Feit.E7OrderSixOriginalRegularFieldR48
feit_assert_module_axioms Feit.E7OrderSixOriginalOddSameSpaceR48
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixMovedJordanR48.original_moved_quotient_twist
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixMovedJordanR48.original_moved_restricted_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixMovedJordanR48.original_moved_field_parent
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixMovedFieldR48.original_parameter_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixMovedFieldR48.original_moved_field_bound
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalNineRestrictionsR48.original_nine_restrictions
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalNineRestrictionsR48.original_nine_on_group
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalNineFieldsR48.original_faithful_nine_fields
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRegularGlueR48.original_prescribed_generator_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRegularGlueR48.original_regular_extension
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRegularFieldR48.original_same_extension_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalOddSameSpaceR48.original_odd_on_same_space
feit_report_type Feit.E7OrderSixMovedFieldR48.original_moved_field_bound
feit_report_type Feit.E7OrderSixOriginalNineFieldsR48.original_faithful_nine_fields
feit_report_type Feit.E7OrderSixOriginalRegularGlueR48.original_regular_extension
feit_report_type Feit.E7OrderSixOriginalRegularFieldR48.original_same_extension_field
feit_report_type Feit.E7OrderSixOriginalOddSameSpaceR48.original_odd_on_same_space

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E7OrderSixMovedJordanR48,
    `Feit.E7OrderSixMovedFieldR48,
    `Feit.E7OrderSixOriginalNineRestrictionsR48,
    `Feit.E7OrderSixOriginalNineFieldsR48,
    `Feit.E7OrderSixOriginalRegularGlueR48,
    `Feit.E7OrderSixOriginalRegularFieldR48,
    `Feit.E7OrderSixOriginalOddSameSpaceR48] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module inventory {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
