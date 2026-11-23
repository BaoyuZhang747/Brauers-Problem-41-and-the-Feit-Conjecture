import Feit.AxiomGate
import Feit.OddDOriginalCliffordExponentR58

/-! Focused first-own of the original Clifford exponent application. Four stored
exports, three theorem controls, four individual telescopes, the precise Prop
source structure/mk diagnostics, and full optional-value inventory. No inhabitant. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalCliffordExponentR58.OriginalFixedCentreInput,
      `Feit.OddDOriginalCliffordExponentR58.original_B_four,
      `Feit.OddDOriginalCliffordExponentR58.original_centre_four,
      `Feit.OddDOriginalCliffordExponentR58.original_central_values] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalCliffordExponentR58
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCliffordExponentR58.original_B_four
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCliffordExponentR58.original_centre_four
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCliffordExponentR58.original_central_values
feit_report_type Feit.OddDOriginalCliffordExponentR58.OriginalFixedCentreInput
#print Feit.OddDOriginalCliffordExponentR58.OriginalFixedCentreInput
feit_report_type Feit.OddDOriginalCliffordExponentR58.original_B_four
#print Feit.OddDOriginalCliffordExponentR58.original_B_four
feit_report_type Feit.OddDOriginalCliffordExponentR58.original_centre_four
#print Feit.OddDOriginalCliffordExponentR58.original_centre_four
feit_report_type Feit.OddDOriginalCliffordExponentR58.original_central_values
#print Feit.OddDOriginalCliffordExponentR58.original_central_values

feit_report_type Feit.OddDOriginalCliffordExponentR58.OriginalCliffordInput
feit_report_type Feit.OddDOriginalCliffordExponentR58.OriginalCliffordInput.mk
#print Feit.OddDOriginalCliffordExponentR58.OriginalCliffordInput

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalCliffordExponentR58.OriginalFixedCentreInput,
      `Feit.OddDOriginalCliffordExponentR58.original_B_four,
      `Feit.OddDOriginalCliffordExponentR58.original_centre_four,
      `Feit.OddDOriginalCliffordExponentR58.original_central_values] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalCliffordExponentR58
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
