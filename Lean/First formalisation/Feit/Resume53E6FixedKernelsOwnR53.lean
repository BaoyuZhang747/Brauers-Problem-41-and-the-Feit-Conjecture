import Feit.AxiomGate
import Feit.E6ZeroFixedKernelsR53

/-! First new-only audit of the literal fixed-kernel deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E6ZeroFixedKernelsR53.plane_coordinates,
      `Feit.E6ZeroFixedKernelsR53.plane_swap_coordinates,
      `Feit.E6ZeroFixedKernelsR53.plane_neg_swap_coordinates,
      `Feit.E6ZeroFixedKernelsR53.plane_card,
      `Feit.E6ZeroFixedKernelsR53.plane_swap_fixed_card,
      `Feit.E6ZeroFixedKernelsR53.plane_neg_swap_fixed_card,
      `Feit.E6ZeroFixedKernelsR53.pair_coordinates,
      `Feit.E6ZeroFixedKernelsR53.pair_card,
      `Feit.E6ZeroFixedKernelsR53.pair_swap_fixed_card,
      `Feit.E6ZeroFixedKernelsR53.even_plane_coordinates,
      `Feit.E6ZeroFixedKernelsR53.even_plane_swap_coordinates,
      `Feit.E6ZeroFixedKernelsR53.even_plane_card,
      `Feit.E6ZeroFixedKernelsR53.even_plane_swap_fixed_card,
      `Feit.E6ZeroFixedKernelsR53.plane_rotation_coordinates,
      `Feit.E6ZeroFixedKernelsR53.plane_rotation_fixed_card,
      `Feit.E6ZeroFixedKernelsR53.small_even_plane_coordinates,
      `Feit.E6ZeroFixedKernelsR53.small_even_plane_card,
      `Feit.E6ZeroFixedKernelsR53.small_even_rotation_coordinates,
      `Feit.E6ZeroFixedKernelsR53.small_even_rotation_fixed_card,
      `Feit.E6ZeroFixedKernelsR53.even_plane_rotation_coordinates,
      `Feit.E6ZeroFixedKernelsR53.even_plane_rotation_fixed_card] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.E6ZeroFixedKernelsR53
#print Feit.E6ZeroFixedKernelsR53.Tri3
#print Feit.E6ZeroFixedKernelsR53.Plane
#print Feit.E6ZeroFixedKernelsR53.swap3
#print Feit.E6ZeroFixedKernelsR53.negSwap3
#print Feit.E6ZeroFixedKernelsR53.Pair2
#print Feit.E6ZeroFixedKernelsR53.swap2
#print Feit.E6ZeroFixedKernelsR53.Quad2
#print Feit.E6ZeroFixedKernelsR53.EvenPlane
#print Feit.E6ZeroFixedKernelsR53.swap4
#print Feit.E6ZeroFixedKernelsR53.rot3
#print Feit.E6ZeroFixedKernelsR53.Tri2
#print Feit.E6ZeroFixedKernelsR53.SmallEvenPlane
#print Feit.E6ZeroFixedKernelsR53.rot2
#print Feit.E6ZeroFixedKernelsR53.rot4
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.plane_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.plane_coordinates
#print Feit.E6ZeroFixedKernelsR53.plane_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.plane_swap_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.plane_swap_coordinates
#print Feit.E6ZeroFixedKernelsR53.plane_swap_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.plane_neg_swap_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.plane_neg_swap_coordinates
#print Feit.E6ZeroFixedKernelsR53.plane_neg_swap_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.plane_card
feit_report_type Feit.E6ZeroFixedKernelsR53.plane_card
#print Feit.E6ZeroFixedKernelsR53.plane_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.plane_swap_fixed_card
feit_report_type Feit.E6ZeroFixedKernelsR53.plane_swap_fixed_card
#print Feit.E6ZeroFixedKernelsR53.plane_swap_fixed_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.plane_neg_swap_fixed_card
feit_report_type Feit.E6ZeroFixedKernelsR53.plane_neg_swap_fixed_card
#print Feit.E6ZeroFixedKernelsR53.plane_neg_swap_fixed_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.pair_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.pair_coordinates
#print Feit.E6ZeroFixedKernelsR53.pair_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.pair_card
feit_report_type Feit.E6ZeroFixedKernelsR53.pair_card
#print Feit.E6ZeroFixedKernelsR53.pair_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.pair_swap_fixed_card
feit_report_type Feit.E6ZeroFixedKernelsR53.pair_swap_fixed_card
#print Feit.E6ZeroFixedKernelsR53.pair_swap_fixed_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.even_plane_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.even_plane_coordinates
#print Feit.E6ZeroFixedKernelsR53.even_plane_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.even_plane_swap_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.even_plane_swap_coordinates
#print Feit.E6ZeroFixedKernelsR53.even_plane_swap_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.even_plane_card
feit_report_type Feit.E6ZeroFixedKernelsR53.even_plane_card
#print Feit.E6ZeroFixedKernelsR53.even_plane_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.even_plane_swap_fixed_card
feit_report_type Feit.E6ZeroFixedKernelsR53.even_plane_swap_fixed_card
#print Feit.E6ZeroFixedKernelsR53.even_plane_swap_fixed_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.plane_rotation_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.plane_rotation_coordinates
#print Feit.E6ZeroFixedKernelsR53.plane_rotation_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.plane_rotation_fixed_card
feit_report_type Feit.E6ZeroFixedKernelsR53.plane_rotation_fixed_card
#print Feit.E6ZeroFixedKernelsR53.plane_rotation_fixed_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.small_even_plane_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.small_even_plane_coordinates
#print Feit.E6ZeroFixedKernelsR53.small_even_plane_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.small_even_plane_card
feit_report_type Feit.E6ZeroFixedKernelsR53.small_even_plane_card
#print Feit.E6ZeroFixedKernelsR53.small_even_plane_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.small_even_rotation_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.small_even_rotation_coordinates
#print Feit.E6ZeroFixedKernelsR53.small_even_rotation_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.small_even_rotation_fixed_card
feit_report_type Feit.E6ZeroFixedKernelsR53.small_even_rotation_fixed_card
#print Feit.E6ZeroFixedKernelsR53.small_even_rotation_fixed_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.even_plane_rotation_coordinates
feit_report_type Feit.E6ZeroFixedKernelsR53.even_plane_rotation_coordinates
#print Feit.E6ZeroFixedKernelsR53.even_plane_rotation_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroFixedKernelsR53.even_plane_rotation_fixed_card
feit_report_type Feit.E6ZeroFixedKernelsR53.even_plane_rotation_fixed_card
#print Feit.E6ZeroFixedKernelsR53.even_plane_rotation_fixed_card

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroFixedKernelsR53] do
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
