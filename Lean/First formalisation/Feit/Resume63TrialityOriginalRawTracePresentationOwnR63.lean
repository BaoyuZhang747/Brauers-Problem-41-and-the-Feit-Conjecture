import Feit.AxiomGate
import Feit.TrialityOriginalRawTracePresentationR63

/-! Focused first-own of SAME-scheme original raw trace presentation.
One theorem with strict selected and unfiltered stored-expression checks.
The nonreducing outer traversal exposes every original domain, the constructed
Y/rho contexts and the equality of actual Euler trace functions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityOriginalRawTracePresentationR63.original_raw_trace] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalRawTracePresentationR63
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRawTracePresentationR63.original_raw_trace
feit_report_type Feit.TrialityOriginalRawTracePresentationR63.original_raw_trace
#print Feit.TrialityOriginalRawTracePresentationR63.original_raw_trace

/-! Retained nonreducing structural display: every forall domain, let type/value
and final result is printed. Y/rho must be literal constructions, never supplied
geometry/action/trace outcomes. Both equality endpoints retain the actual Euler
trace constructor. No mathematical proof replay. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.TrialityOriginalRawTracePresentationR63.original_raw_trace
    let info ← getConstInfo target
    let requiredContexts : Array Name := #[`Y, `rho]
    let requiredInputs : Array Name := #[`k, `p, `A, `N, `B, `D, `Fmodel, `stepModel, `Omodel, `hF, `hStep, `hO, `hu, `ho, `hft, `hqc, `hd, `ha, `hb, `C, `ell]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`hRadical, `hAction, `hGeometry, `hTrace, `hEulerTrace].contains n || requiredContexts.contains n then
            throwError "Unexpected supplied action/geometry/trace/context outcome binder {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            if requiredInputs.contains n then
              logInfo m!"FEIT_STORED_CITED_INPUT {n}: {t}"
            let result ← visit fuel (body.instantiate1 x)
            return (result.1, result.2.push n)
        | .letE n t value body nondep =>
          logInfo m!"FEIT_STORED_INPUT_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let result ← visit fuel (body.instantiate1 x)
            return (result.1.push n, result.2)
        | .mdata _ body => visit fuel body
        | _ =>
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          unless e.getAppFn.isConstOf ``Eq do
            throwError "Expected the literal final trace equality"
          let some lhs := e.getAppArgs[1]?
            | throwError "Missing trace equality left endpoint"
          let some rhs := e.getAppArgs[2]?
            | throwError "Missing trace equality right endpoint"
          unless lhs.getAppFn'.isConstOf ``Feit.ClassicalCompactSupportInterfaceR8.eulerTrace &&
              rhs.getAppFn'.isConstOf ``Feit.ClassicalCompactSupportInterfaceR8.eulerTrace do
            throwError "Expected actual Euler trace constructors on both sides"
          logInfo m!"FEIT_STORED_TRACE_RESULT {target}: Eq; both endpoints are actual eulerTrace"
          return (#[], #[])
    let (foundContexts, foundInputs) ← visit 256 info.type
    for n in requiredContexts do
      unless (foundContexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one literal original context let {n}"
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one cited/model premise binder {n}"
    unless foundContexts.size == 2 do
      throwError "Expected exactly two constructed geometry/action context lets"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; both Y/rho contexts and all 21 named input domains present exactly once; no named supplied action/trace outcome"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalRawTracePresentationR63] do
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

