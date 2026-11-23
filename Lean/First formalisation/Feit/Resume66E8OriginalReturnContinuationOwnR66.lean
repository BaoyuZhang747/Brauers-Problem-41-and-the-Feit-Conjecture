import Feit.AxiomGate
import Feit.E8OriginalReturnContinuationR66

/-! Focused first-own of the exact original E8 continuation eliminator.
One stored theorem, one direct control, complete outer and nested telescopes.
Mandatory unfiltered stored-value inventory includes every generated declaration. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E8OriginalGivenPrincipalMatchedR58.with_original_return_payload] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8OriginalReturnContinuationR66
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalGivenPrincipalMatchedR58.with_original_return_payload
feit_report_type Feit.E8OriginalGivenPrincipalMatchedR58.with_original_return_payload
#print Feit.E8OriginalGivenPrincipalMatchedR58.with_original_return_payload

-- Report the actual outer telescope and the complete dependent continuation.
-- Literal Normal letI providers are source-reviewed; their stored let count
-- is observed, never forced by replacing them with ordinary lets.
run_cmd do
  liftTermElabM do
    let declaration := `Feit.E8OriginalGivenPrincipalMatchedR58.with_original_return_payload
    let info ← getConstInfo declaration
    let required : Array Name := #[`W, `T, `hTall, `hlin, `hrays, `hgen, `A0, `param,
      `hA, `hodd, `Q, `tau, `hQ, `haction, `hM, `hpar, `Psi, `hPsi]
    let rec visit (fuel : Nat) (e expected : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Continuation traversal exceeded its 64-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_CONTINUATION_BINDER {n}: {t}"
            let found ← visit fuel (body.instantiate1 x) expected
            return (#[n] ++ found.1, found.2)
        | .letE n t value body nondep =>
          logInfo m!"FEIT_CONTINUATION_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let found ← visit fuel (body.instantiate1 x) expected
            return (found.1, #[n] ++ found.2)
        | .mdata _ body => visit fuel body expected
        | _ =>
          logInfo m!"FEIT_CONTINUATION_CONCLUSION {e}"
          unless ← isDefEq e expected do
            throwError "Continuation does not return the same outer Result"
          return (#[], #[])
    forallTelescope info.type fun hypotheses conclusion => do
      withOptions (fun options => options.setBool `pp.explicit false) do
        let mut consumed := false
        let mut resultFound := false
        for hypothesis in hypotheses do
          let hypothesisType ← inferType hypothesis
          let localDecl ← getFVarLocalDecl hypothesis
          logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          if localDecl.userName == `Result then
            unless ← isDefEq hypothesisType (mkSort .zero) do
              throwError "Result must be an arbitrary Prop"
            unless ← isDefEq hypothesis conclusion do
              throwError "Outer conclusion is not the same Result"
            resultFound := true
          if localDecl.userName == `consume then
            if consumed then throwError "Duplicate consume binder"
            consumed := true
            let (found, contexts) ← visit 64 hypothesisType conclusion
            unless found == required do
              throwError "Expected the exact eighteen continuation binders in order: {found}"
            logInfo m!"FEIT_CONTINUATION_PASS {declaration}: {found.size} exact payload binders; {contexts.size} actual stored context lets; same Result"
        unless consumed && resultFound do
          throwError "Missing Result or consume in the actual outer telescope"
        logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8OriginalReturnContinuationR66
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
