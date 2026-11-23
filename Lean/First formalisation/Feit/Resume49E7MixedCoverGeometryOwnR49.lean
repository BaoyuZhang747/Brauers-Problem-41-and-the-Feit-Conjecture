import Feit.AxiomGate
import Feit.E7MixedOriginalCoverGeometryR49

/-! Focused new-only exact mixed cover audit. Seven serialized theorem values,
seven limited direct controls, one module gate/inventory and two qualified
type reports. Original action faithfulness and source applicability remain
explicit. The image is the original conjugation image, not all Aut(S).
No earlier audit replay; printed elisions remain qualified. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7MixedOriginalCoverGeometryR49.original_projection_surjective,
    `Feit.E7MixedOriginalCoverGeometryR49.original_normal_coordinates,
    `Feit.E7MixedOriginalCoverGeometryR49.original_central_injective,
    `Feit.E7MixedOriginalCoverGeometryR49.original_projection_kernel,
    `Feit.E7MixedOriginalCoverGeometryR49.original_action_image,
    `Feit.E7MixedOriginalCoverGeometryR49.original_centralizer,
    `Feit.E7MixedOriginalCoverGeometryR49.original_centralizer_central] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
feit_assert_module_axioms Feit.E7MixedOriginalCoverGeometryR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCoverGeometryR49.original_projection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCoverGeometryR49.original_normal_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCoverGeometryR49.original_central_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCoverGeometryR49.original_projection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCoverGeometryR49.original_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCoverGeometryR49.original_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCoverGeometryR49.original_centralizer_central
feit_report_type Feit.E7MixedOriginalCoverGeometryR49.original_action_image
feit_report_type Feit.E7MixedOriginalCoverGeometryR49.original_centralizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalCoverGeometryR49] do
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
