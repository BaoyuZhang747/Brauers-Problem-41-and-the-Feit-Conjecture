import Feit.AxiomGate
import Feit.EvenDOriginalRationalRootR49
import Feit.EvenDOriginalCorrectedActorR49

/-! New-only D5 rational correction and corrected actor audit. Five selected
values, two module gates/inventories, four limited direct-premise controls
and three qualified type reports. Original geometric Levi, rational lift,
defect and Lang applicability remain explicit; no whole even-D promotion. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalRationalRootR49.exists_original_rational_correction,
    `Feit.EvenDOriginalCorrectedActorR49.conjugate_inner,
    `Feit.EvenDOriginalCorrectedActorR49.corrected_inner_cyclic_image,
    `Feit.EvenDOriginalCorrectedActorR49.corrected_character_action,
    `Feit.EvenDOriginalCorrectedActorR49.corrected_outer_faithful] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalRationalRootR49
feit_assert_module_axioms Feit.EvenDOriginalCorrectedActorR49
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRationalRootR49.exists_original_rational_correction
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCorrectedActorR49.corrected_inner_cyclic_image
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCorrectedActorR49.corrected_character_action
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCorrectedActorR49.corrected_outer_faithful
feit_report_type Feit.EvenDOriginalRationalRootR49.exists_original_rational_correction
feit_report_type Feit.EvenDOriginalCorrectedActorR49.corrected_inner_cyclic_image
feit_report_type Feit.EvenDOriginalCorrectedActorR49.corrected_outer_faithful

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.EvenDOriginalRationalRootR49,
    `Feit.EvenDOriginalCorrectedActorR49] do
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
