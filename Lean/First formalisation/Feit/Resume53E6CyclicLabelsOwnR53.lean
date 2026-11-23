import Feit.AxiomGate
import Feit.E6ZeroCyclicLabelsR53

/-! First new-only strict audit of the twenty literal E6 cyclic-label deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E6ZeroCyclicLabelsR53.rot_cube,
      `Feit.E6ZeroCyclicLabelsR53.flip_square,
      `Feit.E6ZeroCyclicLabelsR53.flip_rot,
      `Feit.E6ZeroCyclicLabelsR53.ternary_fixed_iff,
      `Feit.E6ZeroCyclicLabelsR53.ternary_orbit_partition,
      `Feit.E6ZeroCyclicLabelsR53.ternary_free_rep_unique,
      `Feit.E6ZeroCyclicLabelsR53.ternary_fixed_card,
      `Feit.E6ZeroCyclicLabelsR53.ternary_moved_card,
      `Feit.E6ZeroCyclicLabelsR53.ternary_free_orbits_card,
      `Feit.E6ZeroCyclicLabelsR53.ternary_repeated_free_card,
      `Feit.E6ZeroCyclicLabelsR53.ternary_distinct_free_card,
      `Feit.E6ZeroCyclicLabelsR53.distinct_representatives,
      `Feit.E6ZeroCyclicLabelsR53.orientation_orbits_distinct,
      `Feit.E6ZeroCyclicLabelsR53.orientation_flip,
      `Feit.E6ZeroCyclicLabelsR53.binary_orbit_partition,
      `Feit.E6ZeroCyclicLabelsR53.binary_free_rep_unique,
      `Feit.E6ZeroCyclicLabelsR53.binary_fixed_card,
      `Feit.E6ZeroCyclicLabelsR53.binary_free_orbits_card,
      `Feit.E6ZeroCyclicLabelsR53.ternary_extension_slots_card,
      `Feit.E6ZeroCyclicLabelsR53.binary_extension_slots_card] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroCyclicLabelsR53
#print Feit.E6ZeroCyclicLabelsR53.Triple
#print Feit.E6ZeroCyclicLabelsR53.rot
#print Feit.E6ZeroCyclicLabelsR53.flip
#print Feit.E6ZeroCyclicLabelsR53.code
#print Feit.E6ZeroCyclicLabelsR53.SameOrbit
#print Feit.E6ZeroCyclicLabelsR53.Fixed
#print Feit.E6ZeroCyclicLabelsR53.FreeRep
#print Feit.E6ZeroCyclicLabelsR53.Repeated
#print Feit.E6ZeroCyclicLabelsR53.TernaryExtensionSlots
#print Feit.E6ZeroCyclicLabelsR53.BinaryExtensionSlots
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.rot_cube
feit_report_type Feit.E6ZeroCyclicLabelsR53.rot_cube
#print Feit.E6ZeroCyclicLabelsR53.rot_cube
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.flip_square
feit_report_type Feit.E6ZeroCyclicLabelsR53.flip_square
#print Feit.E6ZeroCyclicLabelsR53.flip_square
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.flip_rot
feit_report_type Feit.E6ZeroCyclicLabelsR53.flip_rot
#print Feit.E6ZeroCyclicLabelsR53.flip_rot
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.ternary_fixed_iff
feit_report_type Feit.E6ZeroCyclicLabelsR53.ternary_fixed_iff
#print Feit.E6ZeroCyclicLabelsR53.ternary_fixed_iff
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.ternary_orbit_partition
feit_report_type Feit.E6ZeroCyclicLabelsR53.ternary_orbit_partition
#print Feit.E6ZeroCyclicLabelsR53.ternary_orbit_partition
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.ternary_free_rep_unique
feit_report_type Feit.E6ZeroCyclicLabelsR53.ternary_free_rep_unique
#print Feit.E6ZeroCyclicLabelsR53.ternary_free_rep_unique
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.ternary_fixed_card
feit_report_type Feit.E6ZeroCyclicLabelsR53.ternary_fixed_card
#print Feit.E6ZeroCyclicLabelsR53.ternary_fixed_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.ternary_moved_card
feit_report_type Feit.E6ZeroCyclicLabelsR53.ternary_moved_card
#print Feit.E6ZeroCyclicLabelsR53.ternary_moved_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.ternary_free_orbits_card
feit_report_type Feit.E6ZeroCyclicLabelsR53.ternary_free_orbits_card
#print Feit.E6ZeroCyclicLabelsR53.ternary_free_orbits_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.ternary_repeated_free_card
feit_report_type Feit.E6ZeroCyclicLabelsR53.ternary_repeated_free_card
#print Feit.E6ZeroCyclicLabelsR53.ternary_repeated_free_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.ternary_distinct_free_card
feit_report_type Feit.E6ZeroCyclicLabelsR53.ternary_distinct_free_card
#print Feit.E6ZeroCyclicLabelsR53.ternary_distinct_free_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.distinct_representatives
feit_report_type Feit.E6ZeroCyclicLabelsR53.distinct_representatives
#print Feit.E6ZeroCyclicLabelsR53.distinct_representatives
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.orientation_orbits_distinct
feit_report_type Feit.E6ZeroCyclicLabelsR53.orientation_orbits_distinct
#print Feit.E6ZeroCyclicLabelsR53.orientation_orbits_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.orientation_flip
feit_report_type Feit.E6ZeroCyclicLabelsR53.orientation_flip
#print Feit.E6ZeroCyclicLabelsR53.orientation_flip
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.binary_orbit_partition
feit_report_type Feit.E6ZeroCyclicLabelsR53.binary_orbit_partition
#print Feit.E6ZeroCyclicLabelsR53.binary_orbit_partition
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.binary_free_rep_unique
feit_report_type Feit.E6ZeroCyclicLabelsR53.binary_free_rep_unique
#print Feit.E6ZeroCyclicLabelsR53.binary_free_rep_unique
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.binary_fixed_card
feit_report_type Feit.E6ZeroCyclicLabelsR53.binary_fixed_card
#print Feit.E6ZeroCyclicLabelsR53.binary_fixed_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.binary_free_orbits_card
feit_report_type Feit.E6ZeroCyclicLabelsR53.binary_free_orbits_card
#print Feit.E6ZeroCyclicLabelsR53.binary_free_orbits_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.ternary_extension_slots_card
feit_report_type Feit.E6ZeroCyclicLabelsR53.ternary_extension_slots_card
#print Feit.E6ZeroCyclicLabelsR53.ternary_extension_slots_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroCyclicLabelsR53.binary_extension_slots_card
feit_report_type Feit.E6ZeroCyclicLabelsR53.binary_extension_slots_card
#print Feit.E6ZeroCyclicLabelsR53.binary_extension_slots_card

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroCyclicLabelsR53] do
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
