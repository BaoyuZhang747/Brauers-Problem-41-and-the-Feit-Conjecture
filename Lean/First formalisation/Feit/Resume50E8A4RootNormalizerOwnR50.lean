import Feit.AxiomGate
import Feit.E8A4OriginalRootNormalizerR50
import Feit.E8A4OriginalSelfDualGlueR50

/-! First audit of the new same-root-generation normalizer and self-dual
lattice connections only. Original connected-group generation, root
covariance and same-form self-duality remain source applications. Direct-conclusion controls are limited; printed types may
elide. Serialized expressions and the full module gate are exact. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8A4OriginalRootNormalizerR50.original_root_family_map,
    `Feit.E8A4OriginalRootNormalizerR50.original_representative_normalizes,
    `Feit.E8A4OriginalSelfDualGlueR50.original_weight_root_pair_integral,
    `Feit.E8A4OriginalSelfDualGlueR50.original_self_dual_image_ne_bot,
    `Feit.E8A4OriginalSelfDualGlueR50.original_self_dual_lattice_preimage] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4OriginalRootNormalizerR50
feit_assert_module_axioms Feit.E8A4OriginalSelfDualGlueR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRootNormalizerR50.original_root_family_map
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalRootNormalizerR50.original_representative_normalizes
feit_report_type Feit.E8A4OriginalRootNormalizerR50.original_root_family_map
feit_report_type Feit.E8A4OriginalRootNormalizerR50.original_representative_normalizes

feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalSelfDualGlueR50.original_weight_root_pair_integral
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalSelfDualGlueR50.original_self_dual_image_ne_bot
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalSelfDualGlueR50.original_self_dual_lattice_preimage
feit_report_type Feit.E8A4OriginalSelfDualGlueR50.original_weight_root_pair_integral
feit_report_type Feit.E8A4OriginalSelfDualGlueR50.original_self_dual_image_ne_bot
feit_report_type Feit.E8A4OriginalSelfDualGlueR50.original_self_dual_lattice_preimage

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4OriginalRootNormalizerR50,
    `Feit.E8A4OriginalSelfDualGlueR50] do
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
