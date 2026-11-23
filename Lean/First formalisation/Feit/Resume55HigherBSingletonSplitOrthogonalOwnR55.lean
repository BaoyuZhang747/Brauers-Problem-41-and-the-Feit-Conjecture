import Feit.AxiomGate
import Feit.HigherBSingletonSplitOrthogonalR55

/-! First new-only audit of the exact split-form subgroup, block embedding and coefficient action.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.HigherBSingletonSplitOrthogonalR55.orthogonal,
      `Feit.HigherBSingletonSplitOrthogonalR55.specialOrthogonal,
      `Feit.HigherBSingletonSplitOrthogonalR55.embedding,
      `Feit.HigherBSingletonSplitOrthogonalR55.embedding_injective,
      `Feit.HigherBSingletonSplitOrthogonalR55.quadratic_coefficients,
      `Feit.HigherBSingletonSplitOrthogonalR55.coefficients_mem_orthogonal,
      `Feit.HigherBSingletonSplitOrthogonalR55.fieldAction,
      `Feit.HigherBSingletonSplitOrthogonalR55.fieldAction_embedding] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonSplitOrthogonalR55
feit_report_type Feit.HigherBSingletonSplitOrthogonalR55.orthogonal
#print Feit.HigherBSingletonSplitOrthogonalR55.orthogonal

feit_report_type Feit.HigherBSingletonSplitOrthogonalR55.specialOrthogonal
#print Feit.HigherBSingletonSplitOrthogonalR55.specialOrthogonal

feit_report_type Feit.HigherBSingletonSplitOrthogonalR55.embedding
#print Feit.HigherBSingletonSplitOrthogonalR55.embedding

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSplitOrthogonalR55.embedding_injective
feit_report_type Feit.HigherBSingletonSplitOrthogonalR55.embedding_injective
#print Feit.HigherBSingletonSplitOrthogonalR55.embedding_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSplitOrthogonalR55.quadratic_coefficients
feit_report_type Feit.HigherBSingletonSplitOrthogonalR55.quadratic_coefficients
#print Feit.HigherBSingletonSplitOrthogonalR55.quadratic_coefficients

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSplitOrthogonalR55.coefficients_mem_orthogonal
feit_report_type Feit.HigherBSingletonSplitOrthogonalR55.coefficients_mem_orthogonal
#print Feit.HigherBSingletonSplitOrthogonalR55.coefficients_mem_orthogonal

feit_report_type Feit.HigherBSingletonSplitOrthogonalR55.fieldAction
#print Feit.HigherBSingletonSplitOrthogonalR55.fieldAction

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSplitOrthogonalR55.fieldAction_embedding
feit_report_type Feit.HigherBSingletonSplitOrthogonalR55.fieldAction_embedding
#print Feit.HigherBSingletonSplitOrthogonalR55.fieldAction_embedding

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.HigherBSingletonSplitOrthogonalR55.orthogonal,
      `Feit.HigherBSingletonSplitOrthogonalR55.specialOrthogonal,
      `Feit.HigherBSingletonSplitOrthogonalR55.embedding,
      `Feit.HigherBSingletonSplitOrthogonalR55.embedding_injective,
      `Feit.HigherBSingletonSplitOrthogonalR55.quadratic_coefficients,
      `Feit.HigherBSingletonSplitOrthogonalR55.coefficients_mem_orthogonal,
      `Feit.HigherBSingletonSplitOrthogonalR55.fieldAction,
      `Feit.HigherBSingletonSplitOrthogonalR55.fieldAction_embedding] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonSplitOrthogonalR55] do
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

