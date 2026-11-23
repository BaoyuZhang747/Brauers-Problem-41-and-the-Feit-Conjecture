import Feit.AxiomGate
import Feit.OddDOriginalY1ACProjectorR66

/-! Focused first-own of the original y1 A/C chosen-pair saturation. Two
stored theorem exports, two controls and two individual telescopes. Full
mandatory stored-value inventory retains both private proofs, local instances
and all notation/parser/generated declarations without exclusions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1ACProjectorR66.case_A_y1_projector_saturated,
      `Feit.OddDOriginalY1ACProjectorR66.case_C_y1_projector_saturated] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY1ACProjectorR66
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1ACProjectorR66.case_A_y1_projector_saturated
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1ACProjectorR66.case_C_y1_projector_saturated
feit_report_type Feit.OddDOriginalY1ACProjectorR66.case_A_y1_projector_saturated
#print Feit.OddDOriginalY1ACProjectorR66.case_A_y1_projector_saturated
feit_report_type Feit.OddDOriginalY1ACProjectorR66.case_C_y1_projector_saturated
#print Feit.OddDOriginalY1ACProjectorR66.case_C_y1_projector_saturated

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY1ACProjectorR66.case_A_y1_projector_saturated,
      `Feit.OddDOriginalY1ACProjectorR66.case_C_y1_projector_saturated] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1ACProjectorR66
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing complete-inventory value {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
      throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
