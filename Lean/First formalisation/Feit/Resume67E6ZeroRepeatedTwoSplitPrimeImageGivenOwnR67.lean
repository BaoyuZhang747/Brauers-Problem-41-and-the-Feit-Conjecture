import Feit.AxiomGate
import Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67

/-! Strict first stored audit of the SAME repeated nonconstant split character
in defining characteristic two. The actual prime image, conjugated torus,
three-Sylow Delta, restriction, unique real rho, neutral shift and final pair
are constructed inside proofs. The actual geometric quotient is surjective;
its finite fixed-point image is S, not all D. Every original domain is printed.
All authored helpers and all generated stored values remain mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.from_original_repeated_character] do
    let info ← getConstInfo declaration
    let .thmInfo _ := info | throwError "Expected the original repeated theorem"
    unless !info.isUnsafe && !info.isPartial do
      throwError "Unexpected unsafe or partial selected theorem"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar} typeLooseBVar={info.type.hasLooseBVars} valueLooseBVar={value.hasLooseBVars}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar && !info.type.hasLooseBVars && !value.hasLooseBVars do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.from_original_repeated_character
feit_report_type Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.from_original_repeated_character
#print Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.from_original_repeated_character

/-! Retained nonreducing outer traversal, specialized to this original caller.
All supplied domains and the terminal existential are displayed. There are no
outer chosen-context lets: the packet, selected matrices, descent and pair are
constructed inside stored proofs. No semantic alias/continuation detector is
claimed by these literal head/name checks. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.from_original_repeated_character
    let info ← getConstInfo target
    let requiredInputs : Array Name := #[`U, `unipotent, `hinjective, `hrational, `hU, `coefficientLabel, `hlabel, `Gtilde, `JDual, `jParameter, `hs, `hcommon, `J, `hT, `exponent, `hcoprime, `hroot, `hSV, `zeta, `hzeta, `dualTorus, `hsTorus, `conjugationLabel, `hconjugation, `v, `hvTorus, `hvs, `hflip, `phiT, `gammaT, `hfieldJ, `hgraphJ, `D, `piN, `hpiN, `rhoFamily, `hinflateN, `phiN, `gammaN, `hphiN, `hgammaN, `Q, `O, `P, `S, `action, `pi, `hpi, `hkerQ, `chi, `hcentral, `hcyclicD, `hoddD, `hD, `hmap, `chiLift, `hchiLift, `M, `Eset, `hfamily, `uniform, `label0, `hrepeated, `hmoved, `himage, `eQM, `hCoverSquare, `hStep3, `At, `Nt, `quot, `hquot, `quotN, `hquotN, `hsquare, `hkernel, `hCS, `Z, `F, `tau, `i, `hi, `field, `graph, `hcompat, `hgraph, `houter, `f, `e, `m, `hf, `coords, `hfieldCoord, `hO, `hL, `hA, `hpower, `hDfixed, `hDonto, `kAlg, `Galg, `Mfixed, `iM, `K, `hLang, `phiAlg, `FM, `hDomain, `hFM, `gammaAlg, `hgamma, `w, `B0, `Tminus, `Tplus, `hcentralBT, `hgammaB0, `hgammaTminus, `hinterPre, `AtlasSp6, `hAtlas, `piAlg, `hpiAlgOnto, `hpiF, `hpiGamma, `hkerAlg, `hcube, `G2, `B02, `Gm2, `BG2, `eG, `jB2, `cocharacter, `invGm2, `hNeg, `j2, `F_G2, `F_BG2, `hPrimeNatural, `hphi, `n, `hpoint, `hn, `hFn, `V, `iB, `iV, `gammaV, `hBfactor, `hFolded, `hConjV, `hPinned, `multiplication, `hMultiplication, `hClosed, `hImage, `hPointLift, `hB0, `hTminus, `hGeomFiniteType, `hGeomCompact, `hGeomSeparated, `hGeomReduced, `hGeomConnected, `hPrimeFiniteType, `hPrimeCompact, `hPrimeSeparated, `hFrobenius, `eAtlas, `eT, `hInverseSquare, `eTplus, `hcentralDiag, `hTplusSquare, `hTplusGamma, `htF, `hgraphCoord, `jAut, `hjAut, `hjAutSurj, `hconj, `lift, `hlift, `hSub, `hBB, `hBU, `hSmodel, `hcardD, `hnoncomm, `hP, `hcardP, `hfieldAction, `hgraphAction, `Label, `series, `hpartition, `perm, `hperm, `residue, `hSerre, `hNavarro, `Vdual, `Gdual, `representative, `Fdual, `semisimple, `Good, `hgoodE6, `evaluate, `zeta3, `zeta6, `h3, `h6, `neutralIndex, `neutralB, `neutralZ, `neutralS, `hneutralZ, `hneutralZ3, `hneutral, `hsemisimple, `hdualFixed, `classOf, `jDualMap, `jDualParameter, `jUpSeries, `jCanonicalSeries, `jSeriesIsotypy, `dualLine, `dualLineCentral, `dualLineFixed, `hSeriesTwist, `hCentralSemisimple, `hConjugateSemisimple, `hRepresentative, `componentOrder, `hcomponent, `CEblocks, `hblocks, `hCEpublished]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original-input traversal exceeded its 320-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`rho, `labels, `selected, `eQ, `theta0, `givenP, `selectedPair,
              `hselected, `hselectedGiven, `hselectedRational, `hpacketRational,
              `hpacketField, `hthetaField, `hthetaGraph, `htrace, `hinflate, `hinv, `hocc, `hlabels,
              `htransport, `hzero, `hMatched, `matchedData, `hMatchedData, `B, `hgraphB, `hLangB, `u, `t, `hu, `ht, `hcomm, `huB, `htB, `hFu, `hFt, `FB, `hBDomain, `hBpower, `hPre, `hTcard, `hFixedCard, `hTgenerator, `BG, `iBG, `KB, `hBimage, `hnActual, `hFnActual, `FBG, `psiBG, `hPrimeBG, `hBGF, `hBGPsi, `Bsc, `Tsc, `piG, `Fsc, `tauSc, `Tg, `Delta, `boundary, `torus, `connecting, `threeSylow, `honto, `hDelta, `hDeltaT, `hcentralB, `hfieldDelta, `hgraphDelta, `rhoStar, `hrealStar, `eta, `shifted, `hocc].contains n then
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
          let actual (n : Name) : MetaM Expr := do
            let some d := lctx.findFromUserName? n
              | throwError "Missing exact original input {n}"
            return mkFVar d.fvarId
          let declaredType (n : Name) : MetaM Expr := do
            let some d := lctx.findFromUserName? n
              | throwError "Missing exact original input TYPE {n}"
            return d.type
          let ontoType ← declaredType `hpiAlgOnto
          let piFunction ← mkAppM ``DFunLike.coe #[(← actual `piAlg)]
          let piFunction ← instantiateMVars piFunction
          unless !piFunction.hasSorry && !piFunction.hasSyntheticSorry &&
              !piFunction.hasMVar && !piFunction.hasLooseBVars do
            throwError "Original quotient coercion remains unresolved"
          Lean.Meta.check piFunction
          unless ontoType.isAppOfArity ``Function.Surjective 3 &&
              (← isDefEq ontoType.getAppArgs[2]! piFunction) do
            throwError "Geometric surjectivity is not on the SAME original piAlg"
          let imageType ← declaredType `hSmodel
          unless imageType.isAppOfArity ``Eq 3 &&
              imageType.getAppArgs[2]! == (← actual `S) &&
              imageType.getUsedConstants.contains ``Feit.E6ZeroSameBSimpleLiftR55.splitFixed do
            throwError "Fixed-point image dictionary is not the original S equation"
          for input in #[`hDfixed, `hDonto, `hSmodel, `hTplusSquare, `hTplusGamma,
              `hfieldJ, `hfieldAction, `hgraphAction, `hCoverSquare, `hrepeated, `hmoved] do
            logInfo m!"FEIT_REPEATED_ORIGINAL_MODEL_INPUT {input}: {← declaredType input}"
          -- These are literal same-local occurrence guards, not semantic alias detection.
          for (input, needed) in #[
              (`hDfixed, #[`F, `f, `i]), (`hDonto, #[`F, `f, `i]),
              (`hSmodel, #[`phiAlg, `f, `piAlg, `i, `S]),
              (`hTplusSquare, #[`Tplus, `phiAlg, `iM, `w]),
              (`hTplusGamma, #[`Tplus, `gammaAlg]),
              (`hfieldAction, #[`action, `field, `phiN]),
              (`hgraphAction, #[`action, `graph, `gammaN]),
              (`hCoverSquare, #[`piN, `eQM, `pi]),
              (`hrepeated, #[`label0]), (`hmoved, #[`label0])] do
            let t ← declaredType input
            for n in needed do
              let x ← actual n
              unless (t.find? (· == x)).isSome do
                throwError "Original input {input} does not mention SAME local {n}"
          logInfo "FEIT_REPEATED_ORIGINAL_MODEL_GUARDS_PASS"
          let some qDecl := lctx.findFromUserName? `Q
            | throwError "Missing SAME Q in the original result context"
          let some chiDecl := lctx.findFromUserName? `chi
            | throwError "Missing SAME chi in the original result context"
          let ca := carrier.getAppArgs
          unless ca.size == 4 && ca[0]! == mkFVar qDecl.fvarId && ca[2]! == mkFVar chiDecl.fvarId do
            throwError "Matched carrier does not use SAME Q and prescribed chi"
          let actor := ca[3]!
          let aa := actor.getAppArgs
          unless actor.getAppFn'.isConstOf ``Feit.OrdinaryIrreducibleCharacter.automorphismStabilizer &&
              aa.size == 3 && aa[0]! == mkFVar qDecl.fvarId && aa[2]! == mkFVar chiDecl.fvarId do
            throwError "Matched carrier does not use the full SAME chi stabilizer"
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
    let (foundContexts, foundInputs) ← visit 320 info.type
    unless foundContexts.isEmpty do
      throwError "Unexpected outer chosen/outcome context: choices belong to the proof"
    unless foundInputs.size == 276 do
      throwError "Expected exactly276 original/raw forall domains"
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one original/cited input binder {n}"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all 241 original/cited/type names present exactly once; selected packet/matrices/labels/pair are not supplied"


/-! Five authored private objects are selected by exact user name from actual
module inventory. Every full TYPE/BODY is requested; printed omissions remain
an actual-output review obligation. Provider checks below are literal module-wide
occurrences, not a claim that a generated proof is transitively inspected. -/
run_cmd do
  liftTermElabM do
    let environment ← getEnv
    let moduleName := `Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing original repeated module"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing original repeated module data"
    for (user, kindExpected, propExpected) in #[
        (`Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.primeBaseChange, "definition", false),
        (`Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.originalTorus, "definition", false),
        (`Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.square_torus_lang, "theorem", true),
        (`Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.torus_quotient_onto, "theorem", true),
        (`Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.conjugated_torus_bindings, "theorem", true)] do
      let privateNames := moduleData.constNames.filter fun n => Lean.privateToUserName? n == some user
      unless privateNames.size == 1 do throwError "Expected one exact private object {user}"
      let name := privateNames[0]!
      let info ← getConstInfo name
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "definition"
        | _ => "unexpected"
      unless kind == kindExpected && !info.isUnsafe && !info.isPartial &&
          (← isProp info.type) == propExpected do
        throwError "Private original object kind/safety differs: {name}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing original private value {name}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
          !info.type.hasMVar && !info.type.hasFVar && !info.type.hasLooseBVars &&
          !value.hasSorry && !value.hasSyntheticSorry &&
          !value.hasMVar && !value.hasFVar && !value.hasLooseBVars do
        throwError "Original private object has an unresolved expression: {name}"
      logInfo m!"FEIT_REPEATED_PRIVATE_ID {user}: {name} kind={kind} isProp={propExpected}"
      logInfo m!"FEIT_REPEATED_PRIVATE_FLAGS {name}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      withOptions (fun opts => (opts.setBool `pp.explicit true).setBool `pp.proofs true) do
        logInfo m!"FEIT_REPEATED_PRIVATE_TYPE {name}: {info.type}"
        logInfo m!"FEIT_REPEATED_PRIVATE_BODY {name}: {value}"
      logInfo m!"FEIT_REPEATED_PRIVATE_AXIOMS {name}: {← Lean.collectAxioms name}"
    for provider in #[
        `Feit.E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain,
        `Feit.E6CharacteristicTwoSameLangGeometryR66.original_geometry,
        `Feit.E6PreConjugationPositiveDomainR66.original_positive_domain,
        `Feit.E6CharacteristicTwoTorusCardR66.original_torus_card,
        `Feit.E6ZeroOriginalRepeatedCharacterR59.prescribed_repeated_inputs,
        `Feit.E6ZeroDiagonalFixedRhoR56.exists_original_rho,
        `Feit.E6ZeroNeutralCoefficientModelsR57.exists_field_models,
        `Feit.E6ZeroNeutralTwoMatchedR57.two_split_from_original_series] do
      let mut found := false
      for name in moduleData.constNames do
        let info ← getConstInfo name
        let some value := info.value? (allowOpaque := true)
          | throwError "Missing complete provider-search value {name}"
        if value.getUsedConstants.contains provider then
          found := true
          logInfo m!"FEIT_REPEATED_PROVIDER_OCCURRENCE {provider} in {name}"
      unless found do throwError "Missing literal module provider {provider}"

-- The original literal v2 provider has a separately quoted complete expected TYPE.
run_cmd do
  let info ← getConstInfo `Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67.from_original_repeated_character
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
  for moduleName in #[`Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67] do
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
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar && !info.type.hasLooseBVars && !value.hasLooseBVars do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"
