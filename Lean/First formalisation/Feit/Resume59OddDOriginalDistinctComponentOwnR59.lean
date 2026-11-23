import Feit.AxiomGate
import Feit.OddDOriginalDistinctComponentR59

/-! Focused first-own of the original distinct determinant-sign component. Seven
stored exports, four theorem controls, seven telescopes and structure diagnostics.
Unfiltered optional-value inventory retains all private/generated declarations. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalDistinctComponentR59.signSum,
      `Feit.OddDOriginalDistinctComponentR59.evenSigns,
      `Feit.OddDOriginalDistinctComponentR59.oneEven,
      `Feit.OddDOriginalDistinctComponentR59.component_card,
      `Feit.OddDOriginalDistinctComponentR59.component_comm,
      `Feit.OddDOriginalDistinctComponentR59.component_frobenius,
      `Feit.OddDOriginalDistinctComponentR59.all_class_frobenius] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalDistinctComponentR59
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalDistinctComponentR59.component_card
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalDistinctComponentR59.component_comm
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalDistinctComponentR59.component_frobenius
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalDistinctComponentR59.all_class_frobenius
feit_report_type Feit.OddDOriginalDistinctComponentR59.signSum
#print Feit.OddDOriginalDistinctComponentR59.signSum
feit_report_type Feit.OddDOriginalDistinctComponentR59.evenSigns
#print Feit.OddDOriginalDistinctComponentR59.evenSigns
feit_report_type Feit.OddDOriginalDistinctComponentR59.oneEven
#print Feit.OddDOriginalDistinctComponentR59.oneEven
feit_report_type Feit.OddDOriginalDistinctComponentR59.component_card
#print Feit.OddDOriginalDistinctComponentR59.component_card
feit_report_type Feit.OddDOriginalDistinctComponentR59.component_comm
#print Feit.OddDOriginalDistinctComponentR59.component_comm
feit_report_type Feit.OddDOriginalDistinctComponentR59.component_frobenius
#print Feit.OddDOriginalDistinctComponentR59.component_frobenius
feit_report_type Feit.OddDOriginalDistinctComponentR59.all_class_frobenius
#print Feit.OddDOriginalDistinctComponentR59.all_class_frobenius

-- The actual primitive input is a Prop structure; no inhabitant is selected.
#print Feit.OddDOriginalDistinctComponentR59.OriginalComponentInput
#check Feit.OddDOriginalDistinctComponentR59.OriginalComponentInput.mk

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalDistinctComponentR59.signSum,
      `Feit.OddDOriginalDistinctComponentR59.evenSigns,
      `Feit.OddDOriginalDistinctComponentR59.oneEven,
      `Feit.OddDOriginalDistinctComponentR59.component_card,
      `Feit.OddDOriginalDistinctComponentR59.component_comm,
      `Feit.OddDOriginalDistinctComponentR59.component_frobenius,
      `Feit.OddDOriginalDistinctComponentR59.all_class_frobenius] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalDistinctComponentR59
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
