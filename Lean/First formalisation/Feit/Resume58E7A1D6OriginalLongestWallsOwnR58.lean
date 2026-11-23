import Feit.AxiomGate
import Feit.E7A1D6OriginalLongestWallsR58

/-! Focused first-own of the SAME actual E7 longest-wall application.
Three public values/types/bodies/telescopes, one theorem control, and the
complete strict private/generated stored inventory are inspected. The actual
main telescope must retain hsimple and hpair. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7A1D6OriginalLongestWallsR58.originalD4Word,
      `Feit.E7A1D6OriginalLongestWallsR58.originalD5Word,
      `Feit.E7A1D6OriginalLongestWallsR58.original_wall_coordinates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A1D6OriginalLongestWallsR58
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalLongestWallsR58.original_wall_coordinates
feit_report_type Feit.E7A1D6OriginalLongestWallsR58.originalD4Word
#print Feit.E7A1D6OriginalLongestWallsR58.originalD4Word
feit_report_type Feit.E7A1D6OriginalLongestWallsR58.originalD5Word
#print Feit.E7A1D6OriginalLongestWallsR58.originalD5Word
feit_report_type Feit.E7A1D6OriginalLongestWallsR58.original_wall_coordinates
#print Feit.E7A1D6OriginalLongestWallsR58.original_wall_coordinates

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.E7A1D6OriginalLongestWallsR58.originalD4Word,
      `Feit.E7A1D6OriginalLongestWallsR58.originalD5Word,
      `Feit.E7A1D6OriginalLongestWallsR58.original_wall_coordinates] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A1D6OriginalLongestWallsR58] do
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

