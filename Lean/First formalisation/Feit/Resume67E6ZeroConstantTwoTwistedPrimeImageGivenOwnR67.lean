import Feit.AxiomGate
import Feit.E6ZeroConstantTwoTwistedPrimeImageGivenR67

/-! First stored proof check of the SAME prescribed constant-label character.
Packet selection, descended matrices and labels are derived internally.
In literal defining characteristic two, actual field fixation is derived
only for the selected graph-fixed member; the SAME given character is retained.
The actual torus coordinates and inverse-square law derive fixed cardinality three.
The accepted original prime-image construction supplies the exact base-(1,1) Domain,
point range, representative facts and squares; its raw model inputs replace supplied BG data.
The actual same-Lang construction derives the order-eight/order-three tuple;
the derived lower witness has field CF24 with phase exponent one.
The full twisted C(2*f) actor and hm/hmiddle are retained; no split CS3.10
input is supplied. The retained R57 endpoint derives the cyclic extension.
The actual forward dual quotient supplies the same explicit lift image.
Selected/result controls and all private/generated stored values remain strict. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroConstantTwoTwistedPrimeImageGivenR67.from_original_prime_image_character] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroConstantTwoTwistedPrimeImageGivenR67
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroConstantTwoTwistedPrimeImageGivenR67.from_original_prime_image_character
feit_report_type Feit.E6ZeroConstantTwoTwistedPrimeImageGivenR67.from_original_prime_image_character
#print Feit.E6ZeroConstantTwoTwistedPrimeImageGivenR67.from_original_prime_image_character

/-! Retained nonreducing outer traversal, specialized to this original caller.
All supplied domains and the terminal existential are displayed. There are no
outer chosen-context lets: the packet, selected matrices, descent and pair are
constructed inside stored proofs. No semantic alias/continuation detector is
claimed by these literal head/name checks. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.E6ZeroConstantTwoTwistedPrimeImageGivenR67.from_original_prime_image_character
    let info ← getConstInfo target
    let requiredInputs : Array Name := #[`U, `unipotent, `hinjective, `hrational, `hU, `coefficientLabel, `hlabel, `Gtilde, `JDual, `jParameter, `hs, `hcommon, `J, `hT, `exponent, `hcoprime, `hroot, `hSV, `zeta, `hzeta, `dualTorus, `hsTorus, `conjugationLabel, `hconjugation, `v, `hvTorus, `hvs, `hflip, `phiT, `gammaT, `hfieldJ, `hgraphJ, `N, `S, `O, `P, `Q, `phi, `action, `q, `hq, `hqaction, `M, `Eset, `hfamily, `uniform, `label0, `hconstant, `eNM, `eQN, `Z, `F, `tau, `i, `hi, `field, `graph, `hcompat, `hgraph, `houter, `f, `e, `m, `hf, `coords, `hfieldCoord, `hO, `hL, `hA, `hm, `hmiddle, `hfixed, `htF, `hgraphCoord, `pi, `hpi, `hkerQ, `chiQ, `hcentral, `jAut, `hjAut, `hconj, `delta, `hform, `lift, `hlift, `hnoncomm, `hSub, `hBB, `hBU, `Vdual, `G, `Label, `hP, `hcardP, `hAN, `hNN, `hI, `series, `label, `hpartition, `perm, `hperm, `Fbasis, `C, `hSerre, `hNavarro, `parameter, `Fdual, `semisimple, `Good, `hgoodE6, `evaluate, `zeta3, `zeta6, `h3, `h6, `k, `b, `z, `s, `hz, `hz3, `hneutral, `hparameter, `hsemisimple, `hfixedParameter, `componentOrder, `hcomponent, `hmodels, `CEblocks, `hblocks, `hCEpublished, `hpiSquare, `hStep3, `deltaN, `hdeltaSquare, `hPacket, `hN, `hgammaSquare, `hphiSquare, `hgammaDelta, `upSeries, `hCanonicalSeries, `dualQuotient, `hDualParameter, `jSemisimple, `hJSemisimple, `hRestrictionSeries, `kAlg, `Galg, `Mfixed, `iM, `K, `hLang, `phiAlg, `FM, `hDomain, `hFM, `gammaAlg, `hgamma, `w, `B0, `Tminus, `Tplus, `hcentralBT, `hgammaB0, `hgammaTminus, `hinter, `AtlasSp6, `hAtlas, `piAlg, `hpiF, `hpiGamma, `hkerAlg, `hcube, `eAtlas, `eT, `hInverseSquare, `G2, `B02, `Gm2, `BG2, `eG, `jB2, `cocharacter, `invGm2, `hNeg, `j2, `F_G2, `F_BG2, `hPrimeNatural, `hphi, `n, `hpoint, `hn, `hFn, `V, `iB, `iV, `gammaV, `hBfactor, `hFolded, `hConjV, `hPinned, `multiplication, `hMultiplication, `hClosed, `hImage, `hPointLift, `hB0, `hTminus, `hGeomFiniteType, `hGeomCompact, `hGeomSeparated, `hGeomReduced, `hGeomConnected, `hPrimeFiniteType, `hPrimeCompact, `hPrimeSeparated, `hFrobenius]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`rho, `labels, `selected, `eQ, `theta0, `givenP, `selectedPair,
              `hselected, `hselectedGiven, `hselectedRational, `hpacketRational,
              `hpacketField, `hthetaField, `hthetaGraph, `htrace, `hinflate, `hinv, `hocc, `hlabels,
              `htransport, `hzero, `hMatched, `matchedData, `hMatchedData, `B, `hgraphB, `hLangB, `u, `t, `hu, `ht, `hcomm, `huB, `htB, `hFu, `hFt, `FB, `hBDomain, `hBpower, `hPre, `hTcard, `hFixedCard, `hTgenerator, `BG, `iBG, `KB, `hBimage, `hnActual, `hFnActual, `FBG, `psiBG, `hPrimeBG, `hBGF, `hBGPsi].contains n then
            throwError "Unexpected supplied selected-character/trace/label/matched outcome binder {n}"
          if t.getAppFn'.isConstOf ``Feit.Irr then
            throwError "Unexpected supplied selected irreducible character {n}"
          if t.getAppFn'.isConstOf ``Feit.CyclotomicMatchedPairRealization then
            throwError "Unexpected supplied matched-realization carrier {n}"
          if t.getAppFn'.isConstOf ``Nonempty || t.getAppFn'.isConstOf ``Exists then
            if let some carrier := t.getAppArgs[0]? then
              if carrier.getAppFn'.isConstOf ``Feit.CyclotomicMatchedPairRealization then
                throwError "Unexpected supplied existential/nonempty matched realization {n}"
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
          unless e.getAppFn'.isConstOf ``Exists do
            throwError "Expected original existential matched-realization result"
          let some carrier := e.getAppArgs[0]?
            | throwError "Missing existential result carrier"
          unless carrier.getAppFn'.isConstOf ``Feit.CyclotomicMatchedPairRealization do
            throwError "Expected CyclotomicMatchedPairRealization result carrier"
          let lctx ← getLCtx
          let some qDecl := lctx.findFromUserName? `Q
            | throwError "Missing SAME Q in the original result context"
          let some chiDecl := lctx.findFromUserName? `chiQ
            | throwError "Missing SAME chiQ in the original result context"
          let ca := carrier.getAppArgs
          unless ca.size == 4 && ca[0]! == mkFVar qDecl.fvarId && ca[2]! == mkFVar chiDecl.fvarId do
            throwError "Matched carrier does not use SAME Q and prescribed chiQ"
          let actor := ca[3]!
          let aa := actor.getAppArgs
          unless actor.getAppFn'.isConstOf ``Feit.OrdinaryIrreducibleCharacter.automorphismStabilizer &&
              aa.size == 3 && aa[0]! == mkFVar qDecl.fvarId && aa[2]! == mkFVar chiDecl.fvarId do
            throwError "Matched carrier does not use the full SAME chiQ stabilizer"
          let some predicate := e.getAppArgs[1]?
            | throwError "Missing original field/degree result predicate"
          match predicate with
          | .lam n t body bi =>
            withLocalDecl n bi t fun x => do
              let result := body.instantiate1 x
              logInfo m!"FEIT_STORED_MATCHED_RESULT_CARRIER {target}: {carrier}"
              logInfo m!"FEIT_STORED_MATCHED_RESULT_PROPERTIES {target}: {result}"
              unless result.getAppFn'.isConstOf ``And do
                throwError "Expected both original field and degree equalities"
              for equation in result.getAppArgs do
                unless equation.getAppFn'.isConstOf ``Eq do
                  throwError "Expected literal equality in original field/degree result"
              let equations := result.getAppArgs
              unless equations.size == 2 do throwError "Expected two result equations"
              let fieldArgs := equations[0]!.getAppArgs
              let degreeArgs := equations[1]!.getAppArgs
              unless fieldArgs.size == 3 && degreeArgs.size == 3 do
                throwError "Expected complete equality argument spines"
              let fieldRhs := fieldArgs[2]!
              let cfArgs := fieldRhs.getAppArgs
              unless fieldRhs.getAppFn'.isConstOf ``Feit.cyclotomicField && cfArgs.size == 1 do
                throwError "Expected literal cyclotomicField result"
              unless (← isDefEq cfArgs[0]! (mkNatLit 24)) &&
                  (← isDefEq degreeArgs[2]! (mkNatLit 1)) do
                throwError "Expected exact CF24 and degree1 result"
          | _ => throwError "Expected literal existential predicate lambda"
          return (#[], #[])
    let (foundContexts, foundInputs) ← visit 256 info.type
    unless foundContexts.isEmpty do
      throwError "Unexpected outer chosen/outcome context: choices belong to the proof"
    unless foundInputs.size == 254 do
      throwError "Expected exactly254 original/raw forall domains"
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one original/cited input binder {n}"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all 221 original/cited/type names present exactly once; selected packet/matrices/labels/pair are not supplied"


/-! Two exact cached public providers and the observed private v2 certificate.
Occurrence guards are literal stored-expression checks, not transitive search.
The private certificate's entire TYPE is checked against the original four-node
zero-pairing statement. Nothing is exempt from the full inventory below. -/
run_cmd do
  let info ← getConstInfo `Feit.E6ZeroConstantTwoTwistedPrimeImageGivenR67.from_original_prime_image_character
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing original prime-image caller value"
  let used := value.getUsedConstants
  for provider in #[`Feit.E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain,
      `Feit.E6ZeroConstantTwoTwistedTorusGivenR66.from_original_torus_character] do
    unless used.contains provider do throwError "Missing literal cached provider {provider}"
    logInfo m!"FEIT_ORIGINAL_PRIME_IMAGE_PROVIDER {provider}"
  let privateName := Lean.mkPrivateNameCore `Feit.E6OriginalPrimeImageDomainR67
    `Feit.E6OriginalPrimeImageDomainR67.original_v2_zero_pairings
  unless info.type.getUsedConstants.contains privateName do
    throwError "Original input TYPE does not use the cached literal v2 certificate"
  let .thmInfo privateInfo ← getConstInfo privateName
    | throwError "Expected cached v2 theorem"
  unless privateInfo.levelParams.isEmpty do throwError "Unexpected v2 certificate universes"
  let privateValue := privateInfo.value
  unless !privateInfo.type.hasSorry && !privateInfo.type.hasSyntheticSorry &&
      !privateInfo.type.hasMVar && !privateInfo.type.hasFVar &&
      !privateValue.hasSorry && !privateValue.hasSyntheticSorry &&
      !privateValue.hasMVar && !privateValue.hasFVar do
    throwError "Cached v2 certificate has unresolved expressions"
  liftTermElabM do
    let expected ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ i : Fin 4, Feit.E6TwistedAntiOriginalCoordinatesR52.cartan.mulVec
        Feit.E6TwistedAntiOriginalCoordinatesR52.v2
        ((![1,2,3,4] : Fin 4 → Fin 6) i) = 0)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
        expected.hasFVar || expected.hasLooseBVars then
      throwError "Expected private v2 TYPE is not closed"
    unless (← isDefEq privateInfo.type expected) do
      throwError "Cached v2 certificate TYPE is not the exact original statement"
    logInfo m!"FEIT_ORIGINAL_PRIVATE_TYPE_PASS {privateName}: {privateInfo.type}"
  logInfo m!"FEIT_ORIGINAL_PRIVATE_AXIOMS {privateName}: {← Lean.collectAxioms privateName}"
  withScope (fun scope => { scope with opts := scope.opts.setBool `pp.proofs true }) do
    logInfo m!"FEIT_ORIGINAL_PRIVATE_BODY {privateName}: {privateValue}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroConstantTwoTwistedPrimeImageGivenR67] do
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
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"
