import Feit.AxiomGate
import Feit.TrialityVaryingActionReindexR63

/-! Focused first-own of SAME-input varying action coordinate reindexing.
One theorem with strict selected and unfiltered stored-expression checks.
The nonreducing outer traversal exposes original domains, 21 constructed
contexts and the literal equality of rawAction and reindexed modelAction. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityVaryingActionReindexR63.action_reindex] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityVaryingActionReindexR63
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityVaryingActionReindexR63.action_reindex
feit_report_type Feit.TrialityVaryingActionReindexR63.action_reindex
#print Feit.TrialityVaryingActionReindexR63.action_reindex

/-! Retained nonreducing structural display: every forall domain, let type/value
and final result is printed. All 21 constructions must occur as literal lets,
never supplied outcome binders. The stored type retains certificates and the
terminal equality retains both actual action constants. No proof replay. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.TrialityVaryingActionReindexR63.action_reindex
    let info ← getConstInfo target
    let retainsCertificates := (Expr.find?
      (fun e => e.isConstOf ``Feit.TrialityVaryingCertificatesR63.certificates) info.type).isSome
    logInfo m!"FEIT_STORED_CERTIFICATE_DEPENDENCY {target}: {retainsCertificates}"
    unless retainsCertificates do
      throwError "Stored reindex type lost its constructed certificates dependency"
    let requiredContexts : Array Name := #[`I, `skew, `B1, `Q1m, `W1m, `iRaw1trace, `hFactor1trace, `hSquare1trace, `hReg1, `Y1, `a1raw, `b1raw, `s1raw, `t1component, `t1raw, `cUModel, `cJModel, `cert, `ht1raw, `hcUModel, `hcJModel]
    let requiredInputs : Array Name := #[`K, `k, `D, `r, `F, `hpower, `hQuotient, `hProduct, `E, `cU, `hcU, `N, `L, `eN, `eL, `ell, `psiM, `hrestrict, `hpowerM, `A, `hReductive, `hParabolic, `hLevi, `hComplete, `hUnipotentRadical, `hPositive, `eU, `eM, `hUpper, `hLower]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if n == `hRadical || n == `hAction || n == `hGeometry || requiredContexts.contains n then
            throwError "Unexpected supplied action/geometry/context outcome binder {n}"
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
            throwError "Expected the literal final action equality"
          let retainsRaw := (Expr.find?
            (fun x => x.isConstOf ``Feit.TrialityVaryingRawActionR63.rawAction) e).isSome
          let retainsModel := (Expr.find?
            (fun x => x.isConstOf ``Feit.EvenDOriginalBDRNormalTraceR57.modelAction) e).isSome
          logInfo m!"FEIT_STORED_ACTION_RESULT {target}: Eq; rawAction={retainsRaw}; modelAction={retainsModel}"
          unless retainsRaw && retainsModel do
            throwError "Stored equality lost an actual rawAction/modelAction endpoint"
          return (#[], #[])
    let (foundContexts, foundInputs) ← visit 256 info.type
    for n in requiredContexts do
      unless (foundContexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one literal original context let {n}"
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one cited/model premise binder {n}"
    unless foundContexts.size == 21 do
      throwError "Expected exactly 21 constructed reindex context lets"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all 21 required contexts and 30 named input domains present exactly once; no supplied action outcome"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityVaryingActionReindexR63] do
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

