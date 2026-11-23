import Feit.AxiomGate
import Feit.EvenDOriginalPairLiftR50
import Feit.EvenDOriginalRootWordR50

/-! First new-only audit of original rational pair-lift selection and the
same split/twisted graph-field root word. Five selected stored values (one
structural abbreviation), four limited premise controls/qualified20k type
reports, two module gates and complete inventories. Actual parents first.
Normalized dual representatives, original rational models and root-action
source applications remain explicit; whole even-D promotion stays held.
Prior D3, word-generator, norm/Lang and actor audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalPairLiftR50.primalNormalizer,
    `Feit.EvenDOriginalPairLiftR50.original_dual_conjugator_normalizes,
    `Feit.EvenDOriginalPairLiftR50.exists_original_pair_lift,
    `Feit.EvenDOriginalRootWordR50.original_split_root_word,
    `Feit.EvenDOriginalRootWordR50.original_twisted_root_word] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalPairLiftR50
feit_assert_module_axioms Feit.EvenDOriginalRootWordR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalPairLiftR50.original_dual_conjugator_normalizes
feit_report_type Feit.EvenDOriginalPairLiftR50.original_dual_conjugator_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalPairLiftR50.exists_original_pair_lift
feit_report_type Feit.EvenDOriginalPairLiftR50.exists_original_pair_lift
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRootWordR50.original_split_root_word
feit_report_type Feit.EvenDOriginalRootWordR50.original_split_root_word
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRootWordR50.original_twisted_root_word
feit_report_type Feit.EvenDOriginalRootWordR50.original_twisted_root_word

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalPairLiftR50,
      `Feit.EvenDOriginalRootWordR50] do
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
