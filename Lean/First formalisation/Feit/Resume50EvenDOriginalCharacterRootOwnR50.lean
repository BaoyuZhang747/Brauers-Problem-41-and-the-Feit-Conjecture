import Feit.AxiomGate
import Feit.EvenDOriginalSameQuotientInnerR50
import Feit.EvenDOriginalCharacterRootR50

/-! First new-only audit of the SAME quotient inner kernel and internally
selected character root. Four stored values including one restriction
constructor, three limited premise controls and four qualified type reports,
two complete module gates/inventories. Both exact parents must pass first.
Original rational fixed-point/Levi/dual/Lang dictionaries remain explicit;
C2-only previous root-word coverage and whole even-D hold remain unchanged.
No previous audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalSameQuotientInnerR50.original_same_quotient_inner,
    `Feit.EvenDOriginalCharacterRootR50.leviRestriction,
    `Feit.EvenDOriginalCharacterRootR50.leviRestriction_apply,
    `Feit.EvenDOriginalCharacterRootR50.exists_original_character_root] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalSameQuotientInnerR50
feit_assert_module_axioms Feit.EvenDOriginalCharacterRootR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSameQuotientInnerR50.original_same_quotient_inner
feit_report_type Feit.EvenDOriginalSameQuotientInnerR50.original_same_quotient_inner
feit_report_type Feit.EvenDOriginalCharacterRootR50.leviRestriction
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCharacterRootR50.leviRestriction_apply
feit_report_type Feit.EvenDOriginalCharacterRootR50.leviRestriction_apply
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCharacterRootR50.exists_original_character_root
feit_report_type Feit.EvenDOriginalCharacterRootR50.exists_original_character_root

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalSameQuotientInnerR50,
      `Feit.EvenDOriginalCharacterRootR50] do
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
