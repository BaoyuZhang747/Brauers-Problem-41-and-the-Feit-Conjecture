import Feit.AxiomGate
import Feit.TrialityVaryingCertificatesR63

/-! Focused first-own of four SAME-input varying-action certificates.
One theorem, six selected flags and strict unfiltered stored-expression checks.
The nonreducing traversal displays all original domains, seven constructed
contexts and the final four-certificate conjunction. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityVaryingCertificatesR63.certificates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityVaryingCertificatesR63
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityVaryingCertificatesR63.certificates
feit_report_type Feit.TrialityVaryingCertificatesR63.certificates
#print Feit.TrialityVaryingCertificatesR63.certificates

/-! Nonreducing display of every forall domain, let type/value and final result.
Seven original constructions must remain literal lets; no supplied certificate
outcome binder is allowed. The final type must be a four-way conjunction. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.TrialityVaryingCertificatesR63.certificates
    let info ← getConstInfo target
    let requiredContexts : Array Name := #[`I, `skew, `B1, `iRaw1trace, `a1raw, `b1raw, `s1raw]
    let requiredInputs : Array Name := #[`K, `k, `D, `r, `F, `hpower, `hQuotient, `hProduct, `E, `cU, `hcU, `N, `L, `eN, `eL, `ell, `psiM, `hrestrict, `hpowerM, `A, `hReductive, `hParabolic, `hLevi, `hComplete, `hUnipotentRadical, `hPositive]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if n == `hRadical || n == `hAction || n == `hGeometry || n == `hSquare1trace || n == `ha1trace || n == `hb1trace || n == `hs1model || requiredContexts.contains n then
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
          logInfo m!"FEIT_CERTIFICATE_KIND {target} isProp={proposition}"
          unless proposition do
            throwError "Expected a certificate proposition"
          let .app (.app (.const ``And _) c1)
              (.app (.app (.const ``And _) c2)
                (.app (.app (.const ``And _) c3) c4)) := e
            | throwError "Expected the literal four-certificate conjunction"
          for c in #[c1, c2, c3, c4] do
            if c.getAppFn.isConstOf ``And then
              throwError "Unexpected additional conjunction in a certificate slot"
          logInfo m!"FEIT_STORED_CERTIFICATE_RESULT {target}: 4 conjunction leaves; isProp=true"
          return (#[], #[])
    let (foundContexts, foundInputs) ← visit 256 info.type
    for n in requiredContexts do
      unless (foundContexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one literal original context let {n}"
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one cited/model premise binder {n}"
    unless foundContexts.size == 7 do
      throwError "Expected exactly seven constructed certificate context lets"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all 7 required contexts and 26 named input domains present exactly once; no supplied certificate outcome"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityVaryingCertificatesR63] do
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

