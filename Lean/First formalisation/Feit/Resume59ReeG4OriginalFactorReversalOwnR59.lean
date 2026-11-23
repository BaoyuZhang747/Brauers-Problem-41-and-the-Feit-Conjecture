import Feit.AxiomGate
import Feit.ReeG4OriginalFactorReversalR59

/-! First new-only audit of the original Ree paired factor reversal.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.ReeG4OriginalFactorReversalR59.original_involutions,
      `Feit.ReeG4OriginalFactorReversalR59.original_zero_projections,
      `Feit.ReeG4OriginalFactorReversalR59.original_step_squares,
      `Feit.ReeG4OriginalFactorReversalR59.original_levi_squares,
      `Feit.ReeG4OriginalFactorReversalR59.original_image_square] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeG4OriginalFactorReversalR59
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalFactorReversalR59.original_involutions
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalFactorReversalR59.original_zero_projections
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalFactorReversalR59.original_step_squares
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalFactorReversalR59.original_levi_squares
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalFactorReversalR59.original_image_square
feit_report_type Feit.ReeG4OriginalFactorReversalR59.original_involutions
feit_report_type Feit.ReeG4OriginalFactorReversalR59.original_zero_projections
feit_report_type Feit.ReeG4OriginalFactorReversalR59.original_step_squares
feit_report_type Feit.ReeG4OriginalFactorReversalR59.original_levi_squares
feit_report_type Feit.ReeG4OriginalFactorReversalR59.original_image_square
#print Feit.ReeG4OriginalFactorReversalR59.original_involutions
#print Feit.ReeG4OriginalFactorReversalR59.original_zero_projections
#print Feit.ReeG4OriginalFactorReversalR59.original_step_squares
#print Feit.ReeG4OriginalFactorReversalR59.original_levi_squares
#print Feit.ReeG4OriginalFactorReversalR59.original_image_square

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
        `Feit.ReeG4OriginalFactorReversalR59.original_involutions,
      `Feit.ReeG4OriginalFactorReversalR59.original_zero_projections,
      `Feit.ReeG4OriginalFactorReversalR59.original_step_squares,
      `Feit.ReeG4OriginalFactorReversalR59.original_levi_squares,
      `Feit.ReeG4OriginalFactorReversalR59.original_image_square] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ReeG4OriginalFactorReversalR59] do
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

