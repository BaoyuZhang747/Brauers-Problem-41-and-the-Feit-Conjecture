import Feit.AxiomGate
import Feit.EvenDOriginalOperatorGeometryR50
import Feit.EvenDOriginalCharacterOperatorLeviR50

/-! First new-only audit of the primitive original normal-operator geometry
adapter and its same-character final substitution. Two stored theorem values,
two explicit structure/constructor type checks, two limited controls, four
bounded type reports, two gates and full inventories. Both exact math parents
must pass first. Actual original geometric source applications and strict
whole hold remain; no earlier selected/cyclic/operator audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalOperatorGeometryR50.source_for_selected,
    `Feit.EvenDOriginalCharacterOperatorLeviR50.original_character_operator_Levi] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
  for declaration in #[
    `Feit.EvenDOriginalOperatorGeometryR50.Input,
    `Feit.EvenDOriginalOperatorGeometryR50.Input.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_INPUT_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected input type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalOperatorGeometryR50
feit_assert_module_axioms Feit.EvenDOriginalCharacterOperatorLeviR50
feit_report_type Feit.EvenDOriginalOperatorGeometryR50.Input
feit_report_type Feit.EvenDOriginalOperatorGeometryR50.Input.mk
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalOperatorGeometryR50.source_for_selected
feit_report_type Feit.EvenDOriginalOperatorGeometryR50.source_for_selected
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCharacterOperatorLeviR50.original_character_operator_Levi
feit_report_type Feit.EvenDOriginalCharacterOperatorLeviR50.original_character_operator_Levi

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalOperatorGeometryR50,
      `Feit.EvenDOriginalCharacterOperatorLeviR50] do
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
