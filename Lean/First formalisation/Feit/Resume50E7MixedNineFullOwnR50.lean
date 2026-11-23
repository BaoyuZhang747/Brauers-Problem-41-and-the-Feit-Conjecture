import Feit.AxiomGate
import Feit.E7MixedOriginalFullCoverR50
import Feit.E7MixedOriginalFullImageR50
import Feit.E7OrderSixOriginalMixedFullR50

/-! First combined audit of the original full-image connection, same-cover
consumer and same-nine original final caller. Fourteen serialized values,
three structural definitions, eleven limited controls, three module gates and
inventories, six qualified20k reports. Printed elisions and limited controls
are not source-applicability certification. Exact sqrt(3), Jordan/basic-set
source allocation and manuscript-wide closure remain separate. No earlier
nine/phase/original-geometry audit is replayed; the standalone cover audit was
never submitted and is superseded by this combined first audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7MixedOriginalFullImageR50.original_image_top,
    `Feit.E7OrderSixOriginalMixedFullR50.original_mixed_nine_full,
    `Feit.E7MixedOriginalFullCoverR50.original_action_top,
    `Feit.E7MixedOriginalFullCoverR50.original_action_surjective,
    `Feit.E7MixedOriginalFullCoverR50.original_normal_center,
    `Feit.E7MixedOriginalFullCoverR50.originalProjection,
    `Feit.E7MixedOriginalFullCoverR50.originalProjection_surjective,
    `Feit.E7MixedOriginalFullCoverR50.originalProjection_central_kernel,
    `Feit.E7MixedOriginalFullCoverR50.originalCover,
    `Feit.E7MixedOriginalFullCoverR50.originalCover_projection,
    `Feit.E7MixedOriginalFullCoverR50.original_inflation,
    `Feit.E7MixedOriginalFullCoverR50.original_cover_full_stabilizer,
    `Feit.E7MixedOriginalFullCoverR50.original_full_cover,
    `Feit.E7MixedOriginalFullCoverR50.original_full_cover_lower_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalFullCoverR50
feit_assert_module_axioms Feit.E7MixedOriginalFullImageR50
feit_assert_module_axioms Feit.E7OrderSixOriginalMixedFullR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullImageR50.original_image_top
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalMixedFullR50.original_mixed_nine_full
feit_report_type Feit.E7MixedOriginalFullImageR50.original_image_top
feit_report_type Feit.E7OrderSixOriginalMixedFullR50.original_mixed_nine_full
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullCoverR50.original_action_top
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullCoverR50.original_action_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullCoverR50.original_normal_center
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullCoverR50.originalProjection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullCoverR50.originalProjection_central_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullCoverR50.originalCover_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullCoverR50.original_inflation
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullCoverR50.original_cover_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFullCoverR50.original_full_cover_lower_field
feit_report_type Feit.E7MixedOriginalFullCoverR50.original_action_top
feit_report_type Feit.E7MixedOriginalFullCoverR50.original_cover_full_stabilizer
feit_report_type Feit.E7MixedOriginalFullCoverR50.original_full_cover
feit_report_type Feit.E7MixedOriginalFullCoverR50.original_full_cover_lower_field

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalFullCoverR50,
      `Feit.E7MixedOriginalFullImageR50, `Feit.E7OrderSixOriginalMixedFullR50] do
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
