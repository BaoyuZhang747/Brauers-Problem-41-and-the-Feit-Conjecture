import Feit.AxiomGate
import Feit.TrialityVaryingRawActionOnLocusR66

/-! Focused first-own of the value-backed SAME-input literal-locus action.
One data definition with strict selected and unfiltered stored-expression checks.
The nonreducing outer traversal exposes all original domains, six constructed
contexts and the final MonoidHom result. No theorem falsity control applies. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityVaryingRawActionOnLocusR66.rawActionOnLocus] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityVaryingRawActionOnLocusR66
feit_report_type Feit.TrialityVaryingRawActionOnLocusR66.rawActionOnLocus
#print Feit.TrialityVaryingRawActionOnLocusR66.rawActionOnLocus

/-! Retained nonreducing structural display: every forall domain, let type/value
and final result is printed. Six original constructions must occur as literal
lets, never supplied outcome binders. The stored body must retain the direct
passed rawAction dependency; no reduction or mathematical proof replay. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.TrialityVaryingRawActionOnLocusR66.rawActionOnLocus
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected action value {target}"
    let retainsAction := (Expr.find?
      (fun e => e.isConstOf ``Feit.TrialityVaryingRawActionR63.rawAction) value).isSome
    logInfo m!"FEIT_STORED_ACTION_DEPENDENCY {target}: {retainsAction}"
    unless retainsAction do
      throwError "Stored action body lost its direct passed rawAction dependency"
    let requiredContexts : Array Name := #[`I, `skew, `B1, `Q1m, `W1m, `X]
    let requiredInputs : Array Name := #[`K, `k, `D, `r, `F, `hpower, `hQuotient, `hProduct, `E, `cU, `hcU, `N, `L, `eN, `eL, `ell, `psiM, `hrestrict, `hpowerM, `A, `hReductive, `hParabolic, `hLevi, `hComplete, `hUnipotentRadical, `hPositive]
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
          if n == `X then
            let literalLocus := value.getAppFn.isConstOf ``Feit.HomogeneousLangFiberR8.locus
            logInfo m!"FEIT_LITERAL_LOCUS_CONTEXT {target}: {literalLocus}"
            unless literalLocus do
              throwError "Expected X to be the literal SAME locus construction"
          logInfo m!"FEIT_STORED_INPUT_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let result ← visit fuel (body.instantiate1 x)
            return (result.1.push n, result.2)
        | .mdata _ body => visit fuel body
        | _ =>
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          let proposition ← isProp e
          logInfo m!"FEIT_DATA_KIND {target} isProp={proposition}"
          if proposition then
            throwError "Expected a result-bearing action, not a proposition"
          unless e.getAppFn.isConstOf ``MonoidHom do
            throwError "Expected the literal final MonoidHom result"
          logInfo m!"FEIT_STORED_ACTION_RESULT {target}: MonoidHom; isProp=false"
          return (#[], #[])
    let (foundContexts, foundInputs) ← visit 256 info.type
    for n in requiredContexts do
      unless (foundContexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one literal original context let {n}"
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one cited/model premise binder {n}"
    unless foundContexts.size == 6 do
      throwError "Expected exactly six constructed action context lets"
    unless foundInputs.size == 32 do
      throwError "Expected exactly the original thirty-two forall binders"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all 6 required contexts and 26 named input domains present exactly once; no supplied action outcome"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityVaryingRawActionOnLocusR66] do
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

