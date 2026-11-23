import Feit.AxiomGate
import Feit.EvenDOriginalGeometricLiftR50
import Feit.EvenDOriginalCharacterPairLiftR50

/-! First new-only audit of initial rational Levi choice and full pair lift
from the SAME ambient ordinary character. Three stored theorem values,
three limited premise controls/qualified20k type reports, two complete
module gates/inventories. Both parents must actually pass first.
Literal reductive fixed points, dual Levi/normalized rational representative
and ordinary series source applications remain explicit. Whole even-D is
held; earlier pair-lift/root-word and D3 audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalGeometricLiftR50.original_parameter_conjugator,
    `Feit.EvenDOriginalGeometricLiftR50.exists_original_geometric_lift,
    `Feit.EvenDOriginalCharacterPairLiftR50.exists_original_character_pair_lift] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalGeometricLiftR50
feit_assert_module_axioms Feit.EvenDOriginalCharacterPairLiftR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGeometricLiftR50.original_parameter_conjugator
feit_report_type Feit.EvenDOriginalGeometricLiftR50.original_parameter_conjugator
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalGeometricLiftR50.exists_original_geometric_lift
feit_report_type Feit.EvenDOriginalGeometricLiftR50.exists_original_geometric_lift
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCharacterPairLiftR50.exists_original_character_pair_lift
feit_report_type Feit.EvenDOriginalCharacterPairLiftR50.exists_original_character_pair_lift

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalGeometricLiftR50,
      `Feit.EvenDOriginalCharacterPairLiftR50] do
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
