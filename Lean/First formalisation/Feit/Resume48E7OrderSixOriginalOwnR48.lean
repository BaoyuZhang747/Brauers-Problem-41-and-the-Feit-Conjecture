import Feit.AxiomGate
import Feit.E7OrderSixSelectedPowersR47
import Feit.E7OrderSixSelectedJordanR47
import Feit.E7OrderSixOriginalFixedPairR47
import Feit.E7OrderSixOriginalPairedMatchedR48
import Feit.E7OrderSixOriginalLabelsR48
import Feit.E7OrderSixOriginalCensusR48
import Feit.E7OrderSixOriginalFamilyInputsR48
import Feit.E7OrderSixOriginalAllPairedR48
import Feit.E7OrderSixMovedScalarR48

/-! Focused new-only order-six original36 paired and actual45 census audit.
Checks exact serialized declarations and local module gates; source input
inhabitation, qmod12 form identification and the nine moved conclusions
remain separate. Limited direct-conclusion controls are not full hypothesis
analysis; qualified printed types can elide text. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E7OrderSixSelectedPowersR47.original_lift_power,
    `Feit.E7OrderSixSelectedJordanR47.original_order_six_twist,
    `Feit.E7OrderSixSelectedJordanR47.original_field_quotient_twist,
    `Feit.E7OrderSixOriginalFixedPairR47.original_fixed_pair,
    `Feit.E7OrderSixOriginalPairedMatchedR48.original_paired_matched,
    `Feit.E7OrderSixOriginalLabelsR48.representative_exhausts,
    `Feit.E7OrderSixOriginalLabelsR48.representative_orbit_iff,
    `Feit.E7OrderSixOriginalLabelsR48.fixed_iff_paired,
    `Feit.E7OrderSixOriginalCensusR48.original_factor_fixed27,
    `Feit.E7OrderSixOriginalCensusR48.original_factor_swapped18,
    `Feit.E7OrderSixOriginalCensusR48.original_factor_fixed_partition_on_group,
    `Feit.E7OrderSixOriginalCensusR48.original_census45,
    `Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.componentSource,
    `Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.matched,
    `Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.fixed_matched,
    `Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.original_factor_fixed_paired18,
    `Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.original_factor_swapped_paired18,
    `Feit.E7OrderSixOriginalAllPairedR48.SignedSource.signSource,
    `Feit.E7OrderSixOriginalAllPairedR48.original_all36,
    `Feit.E7OrderSixMovedScalarR48.original_moved_lift_power] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected serialized value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixSelectedPowersR47
feit_assert_module_axioms Feit.E7OrderSixSelectedJordanR47
feit_assert_module_axioms Feit.E7OrderSixOriginalFixedPairR47
feit_assert_module_axioms Feit.E7OrderSixOriginalPairedMatchedR48
feit_assert_module_axioms Feit.E7OrderSixOriginalLabelsR48
feit_assert_module_axioms Feit.E7OrderSixOriginalCensusR48
feit_assert_module_axioms Feit.E7OrderSixOriginalFamilyInputsR48
feit_assert_module_axioms Feit.E7OrderSixOriginalAllPairedR48
feit_assert_module_axioms Feit.E7OrderSixMovedScalarR48

feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixSelectedPowersR47.original_lift_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixSelectedJordanR47.original_order_six_twist
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixSelectedJordanR47.original_field_quotient_twist
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFixedPairR47.original_fixed_pair
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalPairedMatchedR48.original_paired_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLabelsR48.representative_exhausts
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLabelsR48.representative_orbit_iff
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLabelsR48.fixed_iff_paired
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalCensusR48.original_factor_fixed27
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalCensusR48.original_factor_swapped18
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalCensusR48.original_factor_fixed_partition_on_group
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalCensusR48.original_census45
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.matched
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.fixed_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.original_factor_fixed_paired18
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.original_factor_swapped_paired18

feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalAllPairedR48.original_all36
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixMovedScalarR48.original_moved_lift_power
feit_report_type Feit.E7OrderSixOriginalAllPairedR48.original_all36
feit_report_type Feit.E7OrderSixMovedScalarR48.original_moved_lift_power
feit_report_type Feit.E7OrderSixOriginalCensusR48.original_census45
feit_report_type Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.original_factor_fixed_paired18
feit_report_type Feit.E7OrderSixOriginalFamilyInputsR48.FamilySource.original_factor_swapped_paired18
feit_report_type Feit.E7OrderSixOriginalPairedMatchedR48.original_paired_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E7OrderSixSelectedPowersR47,
    `Feit.E7OrderSixSelectedJordanR47,
    `Feit.E7OrderSixOriginalFixedPairR47,
    `Feit.E7OrderSixOriginalPairedMatchedR48,
    `Feit.E7OrderSixOriginalLabelsR48,
    `Feit.E7OrderSixOriginalCensusR48,
    `Feit.E7OrderSixOriginalFamilyInputsR48,
    `Feit.E7OrderSixOriginalAllPairedR48,
    `Feit.E7OrderSixMovedScalarR48] do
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
