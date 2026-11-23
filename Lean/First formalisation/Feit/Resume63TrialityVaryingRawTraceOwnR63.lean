import Feit.AxiomGate
import Feit.TrialityVaryingRawTraceR63

/-! Focused first-own of the SAME-input rawAction Euler-trace equality.
One theorem, six selected flags and strict unfiltered stored-expression checks.
Nonreducing traversal retains all original domains and ten constructed contexts;
the result must compare actual Euler functions with the passed rawAction. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityVaryingRawTraceR63.euler_trace] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityVaryingRawTraceR63
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityVaryingRawTraceR63.euler_trace
feit_report_type Feit.TrialityVaryingRawTraceR63.euler_trace
#print Feit.TrialityVaryingRawTraceR63.euler_trace

/-! Display every forall domain, let type/value and final trace equality.
Ten original constructions remain literal lets, never supplied outcomes.
The stored proof must specialize ProductTrace; both result sides are Euler traces. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.TrialityVaryingRawTraceR63.euler_trace
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected trace proof {target}"
    let retainsTrace := (Expr.find?
      (fun e => e.isConstOf ``Feit.EvenDOriginalProductTraceR58.euler_trace) value).isSome
    logInfo m!"FEIT_STORED_TRACE_DEPENDENCY {target}: {retainsTrace}"
    unless retainsTrace do
      throwError "Stored proof lost its direct retained ProductTrace dependency"
    let requiredContexts : Array Name := #[`I, `skew, `B1, `Q1m, `W1m, `iRaw1trace, `hFactor1trace, `hSquare1trace, `hReg1, `Y1]
    let requiredInputs : Array Name := #[`K, `k, `D, `r, `F, `hpower, `hQuotient, `hProduct, `E, `cU, `hcU, `N, `L, `eN, `eL, `ell, `psiM, `hrestrict, `hpowerM, `A, `hReductive, `hParabolic, `hLevi, `hComplete, `hUnipotentRadical, `hPositive, `p, `hp, `C, `hSupport, `hIso, `qell]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if n == `hRadical || n == `hAction || n == `hGeometry || n == `hTrace || n == `hProductTrace || n == `hSquare1trace || n == `ha1trace || n == `hb1trace || n == `hs1model || requiredContexts.contains n then
            throwError "Unexpected supplied certificate/action/geometry/context outcome binder {n}"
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
          let proposition ← isProp e
          logInfo m!"FEIT_TRACE_KIND {target} isProp={proposition}"
          unless proposition do
            throwError "Expected a trace equality proposition"
          let .app (.app (.app (.const ``Eq _) _) lhs) rhs := e
            | throwError "Expected literal equality of the two Euler functions"
          unless lhs.getAppFn.isConstOf ``Feit.ClassicalCompactSupportInterfaceR8.eulerTrace &&
              rhs.getAppFn.isConstOf ``Feit.ClassicalCompactSupportInterfaceR8.eulerTrace do
            throwError "Both result sides must retain the actual Euler trace operator"
          let retainsRawAction := (Expr.find?
            (fun e => e.isConstOf ``Feit.TrialityVaryingRawActionR63.rawAction) lhs).isSome
          let retainsComparison := (Expr.find?
            (fun e => e.isConstOf ``Feit.TrialityOriginalSkewSourceR50.comparisonData) rhs).isSome
          unless retainsRawAction && retainsComparison do
            throwError "Trace result lost the SAME rawAction or original comparisonData"
          logInfo m!"FEIT_STORED_TRACE_RESULT {target}: same Euler operators; rawAction={retainsRawAction}; comparisonData={retainsComparison}; isProp=true"
          return (#[], #[])
    let (foundContexts, foundInputs) ← visit 256 info.type
    for n in requiredContexts do
      unless (foundContexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one literal original context let {n}"
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one cited/model premise binder {n}"
    unless foundContexts.size == 10 do
      throwError "Expected exactly ten constructed trace context lets"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all 10 required contexts and 32 named input domains present exactly once; no supplied trace outcome"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityVaryingRawTraceR63] do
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

