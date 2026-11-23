import Feit.AxiomGate
import Feit.OddDOriginalY0GivenPairLineR66

/-! Strict first audit of the GIVEN-character conjugated-pair line.
One data export and one theorem, one conclusion control and two individual
telescopes. Full mandatory stored-value inventory retains both private proofs,
local instance declarations and every generated value without exemption. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY0GivenPairLineR66.conjugatedTheta,
      `Feit.OddDOriginalY0GivenPairLineR66.original_y0_given_conjugated_pair_line] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY0GivenPairLineR66
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0GivenPairLineR66.original_y0_given_conjugated_pair_line
feit_report_type Feit.OddDOriginalY0GivenPairLineR66.conjugatedTheta
#print Feit.OddDOriginalY0GivenPairLineR66.conjugatedTheta
feit_report_type Feit.OddDOriginalY0GivenPairLineR66.original_y0_given_conjugated_pair_line
#print Feit.OddDOriginalY0GivenPairLineR66.original_y0_given_conjugated_pair_line

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY0GivenPairLineR66.conjugatedTheta,
      `Feit.OddDOriginalY0GivenPairLineR66.original_y0_given_conjugated_pair_line] do
      let info ← getConstInfo declaration
      let proposition ← isProp info.type
      let expected : Bool := declaration != `Feit.OddDOriginalY0GivenPairLineR66.conjugatedTheta
      logInfo m!"FEIT_DECLARATION_KIND {declaration} isProp={proposition}"
      unless proposition == expected do
        throwError "Unexpected proposition/data kind {declaration}"
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0GivenPairLineR66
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
