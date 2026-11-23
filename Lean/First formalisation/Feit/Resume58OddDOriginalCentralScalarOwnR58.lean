import Feit.AxiomGate
import Feit.OddDOriginalCentralScalarR58

/-! First own audit of the actual central-character scalar restriction.
Three data exports and one theorem, individual telescopes and full strict inventory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalCentralScalarR58.centralPart, `Feit.OddDOriginalCentralScalarR58.centralPartInclusion, `Feit.OddDOriginalCentralScalarR58.centralCharacter, `Feit.OddDOriginalCentralScalarR58.original_central_scalar_small_field_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalCentralScalarR58
feit_report_type Feit.OddDOriginalCentralScalarR58.centralPart
#print Feit.OddDOriginalCentralScalarR58.centralPart
feit_report_type Feit.OddDOriginalCentralScalarR58.centralPartInclusion
#print Feit.OddDOriginalCentralScalarR58.centralPartInclusion
feit_report_type Feit.OddDOriginalCentralScalarR58.centralCharacter
#print Feit.OddDOriginalCentralScalarR58.centralCharacter
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCentralScalarR58.original_central_scalar_small_field_matched
feit_report_type Feit.OddDOriginalCentralScalarR58.original_central_scalar_small_field_matched
#print Feit.OddDOriginalCentralScalarR58.original_central_scalar_small_field_matched

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalCentralScalarR58.centralPart, `Feit.OddDOriginalCentralScalarR58.centralPartInclusion, `Feit.OddDOriginalCentralScalarR58.centralCharacter, `Feit.OddDOriginalCentralScalarR58.original_central_scalar_small_field_matched] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalCentralScalarR58] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

