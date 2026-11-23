import Feit.AxiomGate
import Feit.EvenSymplecticNonidentityNormalizedR66

/-! Strict audit of the SAME-witness Type C normalized beta application.
All inherited and actual scheme/fixed-group input domains are printed.
Selected coordinates/beta/operator transports remain results; all private and
generated stored values are mandatory with no exemptions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.EvenSymplecticNonidentityNormalizedR66.original_given_normalized] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenSymplecticNonidentityNormalizedR66
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticNonidentityNormalizedR66.original_given_normalized
feit_report_type Feit.EvenSymplecticNonidentityNormalizedR66.original_given_normalized
#print Feit.EvenSymplecticNonidentityNormalizedR66.original_given_normalized

run_cmd do
  liftTermElabM do
    for (target, requiredDependencies) in #[
        (`Feit.EvenSymplecticNonidentityNormalizedR66.original_given_normalized,
          #[``Feit.EvenSymplecticNonidentitySchemeR66.original_given_scheme])] do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing stored selected body {target}"
      for dependency in requiredDependencies do
        let retained := (Expr.find? (fun e => e.isConstOf dependency) value).isSome
        logInfo m!"FEIT_STORED_DEPENDENCY {target} {dependency}: {retained}"
        unless retained do
          throwError "Missing exact stored construction dependency {dependency} in {target}"
      let isMain := target == `Feit.EvenSymplecticNonidentityNormalizedR66.original_given_normalized
      let requiredContexts : Array Name := if isMain then #[`a, `d, `r] else #[]
      let requiredInputs : Array Name := if isMain then
        #[ `K, `n, `f, `hn, `hf, `hcard, `hFieldOrder, `hAut, `hOuter, `G, `X, `T, `D, `Q, `Qstar, `x, `M, `lower, `dualLevi, `i, `s, `hs, `hcentral, `globalSeries, `rationalSeries, `phiStar, `chi, `hchi, `hfieldCovariance, `hpartition, `hdual, `hclasses, `dualAction, `hdualNormalizer, `hglobalCovariance, `hcovariance, `Fstar, `hrational, `q, `hq, `qstar, `duality, `hrepresentative, `hqker, `hqstar, `hqstarKer, `hLeviInner, `hLowerInner, `hnonempty, `hLowerPartition, `frob, `e, `he, `hfixed, `hphi, `primalLevi, `hLevi, `hLeviAction, `hFstable, `hLangLevi, `hLangRoot, `R, `rankSign, `hSigned, `hGalois, `hDLCovariance, `hRestriction, `n0, `t, `blockSize, `hblockPositive, `hrank, `hOrderAmbient, `hOrderLevi, `k, `Kmodel, `GA, `H, `iota, `Phi, `pointEquiv, `hPointFrob, `FH, `hFHsquare, `hDomainPhi, `hDomainFH, `eFixed, `heFixed, `eLevi, `heLevi, `hSchemeRestriction ]
        else #[`K, `n]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
        match fuel with
        | 0 => throwError "Stored input traversal exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if isMain && (requiredContexts.contains n ||
                #[`hchiFixed, `hSelected, `hpair, `hy, `l, `u, `b,
                  `hroot, `hnorm, `horderCorrected, `hfull, `hsame,
                  `hRadical, `hMatched, `beta, `hbetaFixed, `hfield, `hComparison,
                  `hproper, `hvaluation, `hLeviOrder, `hRootCount,
                  `tau, `Sigma, `hFh, `hSigmaDomain, `hTauDomain,
                  `hSigmaReturn, `hTauReturn, `hLangWitness, `hFixedMap,
                  `jFixed, `jS, `hAction, `hSchemeReturn,
                  `eN, `Mprime, `eM, `bPrime, `betaPrime, `Rprime, `seriesPrime,
                  `hTransport, `hBetaValue, `hBetaField, `hBetaFixed, `hOperator,
                  `hSign, `hUnique, `hSeries, `hMember].contains n) then
              throwError "Unexpected supplied selected/corrected outcome binder {n}"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_STORED_INPUT_BINDER {target} {n}: {t}"
              if requiredInputs.contains n then
                logInfo m!"FEIT_STORED_CITED_INPUT {target} {n}: {t}"
              let result ← visit fuel (body.instantiate1 x)
              return (result.1, result.2.push n)
          | .letE n t value body nondep =>
            logInfo m!"FEIT_STORED_INPUT_CONTEXT {target} {n}: {t} := {value}"
            withLetDecl n t value (nondep := nondep) fun x => do
              let result ← visit fuel (body.instantiate1 x)
              return (result.1.push n, result.2)
          | .mdata _ body => visit fuel body
          | _ =>
            logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
            let proposition ← isProp e
            logInfo m!"FEIT_RESULT_KIND {target} isProp={proposition}"
            if isMain then
              unless proposition && e.getAppFn.isConstOf ``And do
                throwError "Expected original properness and unchanged selected-lower conjunction"
              unless (Expr.find? (fun t => t.isConstOf ``Nat.factorization) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``LT.lt) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Exists) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Feit.SelectorStabilizerGeometryR2.automorphisms) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Feit.Irr.field) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Feit.Irr.automorphism) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Feit.FiniteModelSteinbergR11.Domain) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Feit.FiniteModelFixedActionR12.fixedAut) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Feit.GroupSchemeConjugatedFixedInclusionR12.conjugatedFixedMap) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Feit.GroupSchemeConjugatedFixedInclusionR12.conjugatedInclusion) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``MulEquiv.subgroupMap) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``MulAut.congr) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Feit.VirtualFiberProduct.pullbackIrr) e).isSome &&
                  (Expr.find? (fun t => t.isConstOf ``Set.image) e).isSome do
                throwError "Missing original witnesses/properness/scheme or normalized subgroup/character/series transport in result"
            else
              if proposition then
                throwError "Expected an actual group/field-action datum, not a proposition"
            return (#[], #[])
      let (foundContexts, foundInputs) ← visit 256 info.type
      for n in requiredContexts do
        unless (foundContexts.filter (· == n)).size == 1 do
          throwError "Expected exactly one constructed context {target} {n}"
      for n in requiredInputs do
        unless (foundInputs.filter (· == n)).size == 1 do
          throwError "Expected exactly one original domain {target} {n}"
      unless foundContexts.size == requiredContexts.size do
        throwError "Unexpected stored outer let census for {target}"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} lets; {foundInputs.size} forall binders; {requiredInputs.size} named domains; exact constructed contexts retained"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenSymplecticNonidentityNormalizedR66] do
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
