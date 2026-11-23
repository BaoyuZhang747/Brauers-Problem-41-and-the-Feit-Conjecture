import Feit.AxiomGate
import Feit.TrialityVaryingModelEulerTraceR68

/-! Fresh exact-contract audit of the SAME constructed varying-model Euler result.
The expected proposition is elaborated independently from literal source text.
Provider searches certify positive raw saturated occurrences only; full source
and actual-output argument review remain required. No imported body is scanned. -/
open Lean Meta Elab Command
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Feit.AlgebraicSchemeActionR8 Feit.GroupSchemeFixedPointActionR8
open Feit.AlgebraicHomogeneousQuotientStatementR8 Feit.GeneralReductiveDLSourceR57
open Feit.EvenDTrialityVaryingImagesR55 Feit.EvenDOriginalDLVarietyR57
open Feit.ClassicalCompactSupportInterfaceR8
open Feit
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

run_cmd do
  let declaration := `Feit.TrialityVaryingModelEulerTraceR68.model_euler_trace
  let info ← getConstInfo declaration
  let .thmInfo certificate := info | throwError "Expected an ordinary result theorem"
  unless !info.isUnsafe && !info.isPartial && info.levelParams.isEmpty do
    throwError "Unexpected safety or universe parameters"
  let value := certificate.value
  for e in #[info.type,value] do
    if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
      throwError "Selected stored expression is not closed and clean"
  logInfo m!"FEIT_FLAGS {declaration}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
  logInfo m!"FEIT_TYPE {declaration}: {info.type}"
  logInfo m!"FEIT_AXIOMS {declaration}: {← Lean.collectAxioms declaration}"
  withScope (fun scope => {scope with opts := scope.opts.setBool `pp.proofs true}) do
    logInfo m!"FEIT_VALUE {declaration}: {value}"

feit_assert_module_axioms Feit.TrialityVaryingModelEulerTraceR68

-- Full Type0 expected contract; no extraction from the theorem under audit.
run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.TrialityVaryingModelEulerTraceR68.model_euler_trace
    let expected ← Lean.Elab.Term.elabTerm (← `(term|
∀
    (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k]
    (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r + 1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (E : ParabolicData (F := K) D F hQuotient)
    (cU : fixedPoints k E.sigmaM → Aut D.U)
    (hcU : ∀ l, HomogeneousQuotientTranslationsR8.Normalizes k (i := D.i)
      (EvenDOriginalDLOrdinaryR57.lowerPoint D F hQuotient E l) (cU l).hom)
    {N L : Type} [Group N] [Group L]
    (eN : N ≃* fixedPoints k F) (eL : L ≃* fixedPoints k E.sigmaM)
    (ell : E.M ⟶ D.G) (psiM : End E.M)
    (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (hpowerM : psiM ^ (r + 1) = E.sigmaM)
    (A : EvenDOriginalProductModelsR58.ImageParabolics
      D (Fin (r + 1)) (fun a => a.val) E.M ell)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r + 1) => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r + 1) => E.M))
    (hComplete : CompleteQuotient
      (EvenDOriginalProductModelsR58.parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (r + 1)) A.P
        (fun a : Fin (r + 1) => (image D a.val).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain K k
      (∏ᶜ fun _ : Fin (r + 1) => D.G)
      (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (r + 1))
        (fun _ => D.G) (fun _ => D.G)
        (HomogeneousQuotientSkewWordR8.predecessor r)
        (HomogeneousQuotientSkewWordR8.ambientStep k r D.G (Iso.refl D.G) D.psi)))
    [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (qell : CoefficientPrime p),
    let I := EvenDOriginalDLOperatorR57.varyingInput (F := K) (K := k)
      D r F hpower hQuotient hProduct E cU hcU eN eL
    let skew := EvenDTrialityVaryingSkewSourceR55.toSkewData I
    let B1 := @EvenDOriginalProductModelsR58.varyingProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      D r E.M ell psiM hrestrict F E.sigmaM hpower hpowerM
      E.finiteUpper E.finiteLower A hQuotient hReductive hParabolic hLevi
      hComplete hUnipotentRadical hPositive
    let Q1m := EvenDOriginalProductQuotientsR58.radicalQuotient A skew.QG
    let W1m := EvenDOriginalProductQuotientsR58.intersectionQuotient A
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (skew.r + 1))
        (fun _ => skew.G) (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
        (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0))
      skew.P
    let iRaw1trace := HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i
    let hFactor1trace : B1.iU ≫ B1.iP = iRaw1trace :=
      EvenDOriginalProductQuotientsR58.product_radical_factor A
    let hSquare1trace : iRaw1trace ≫ B1.sigma = B1.step ≫ B1.j :=
      (congrArg (fun i => i ≫ B1.sigma) hFactor1trace).symm.trans B1.imageFactorization.symm
    let hReg1 := EvenDOriginalProductRegularityR58.regularity A B1.j
      skew.QG skew.RG skew.P B1.sigma B1.step hSquare1trace
      skew.hXft skew.hXqc skew.hXd
    let Y1 := EvenDOriginalBDRNormalTraceR57.modelGeometry
      B1 Q1m skew.RG W1m hReg1.1 hReg1.2.1 hReg1.2.2
    let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
    let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
    let s1raw := HomogeneousLangProductTranslationDataR8.sourceRestriction
      k (Fin (skew.r + 1)) skew.H skew.cH
    let t1component := HomogeneousSkewLangTranslationR8.targetRestriction
      k skew.r skew.H skew.J0 skew.cH skew.c0
    let t1raw := HomogeneousLangProductTranslationDataR8.targetRestriction
      k (Fin (skew.r + 1))
      (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0) t1component
    ∀ (eU : N ≃* fixedPoints k B1.sigma)
      (eM : L ≃* fixedPoints k B1.sigmaM)
      (hUpper : ∀ n, (eU n).val = a1raw n)
      (hLower : ∀ l, EvenDOriginalBDRNormalTraceR57.lowerPoint B1 (eM l) = b1raw l),
    let cUModel := fun z : fixedPoints k B1.sigmaM => s1raw (eM.symm z)
    let cJModel := fun z : fixedPoints k B1.sigmaM => t1raw (eM.symm z)
    let cert := TrialityVaryingCertificatesR63.certificates K k D r F hpower
      hQuotient hProduct E cU hcU eN eL ell psiM hrestrict hpowerM A
      hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive
    let ht1raw := HomogeneousLangProductTranslationDataR8.target_normalizes
      k (Fin (skew.r + 1)) (fun _ => skew.G)
      (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
      (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0)
      b1raw t1component
      (HomogeneousSkewLangTranslationR8.target_normalizes
        k skew.r skew.G skew.H skew.J0 skew.i skew.j0 skew.psi skew.b
        skew.cH skew.c0 skew.hcH skew.hc0)
    let hcUModel : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B1.iU ≫ B1.iP) (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z)
      (cUModel z).hom :=
      fun z => Eq.mpr
        (congrArg (fun x : base k ⟶ B1.G.X =>
          HomogeneousQuotientTranslationsR8.Normalizes k
            (i := B1.iU ≫ B1.iP) x (s1raw (eM.symm z)).hom)
          ((congrArg (EvenDOriginalBDRNormalTraceR57.lowerPoint B1)
            (eM.apply_symm_apply z)).symm.trans (hLower (eM.symm z))))
        (cert.2.2.2 (eM.symm z))
    let hcJModel : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B1.j) (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z)
      (cJModel z).hom :=
      fun z => Eq.mpr
        (congrArg (fun x : base k ⟶ B1.G.X =>
          HomogeneousQuotientTranslationsR8.Normalizes k
            (i := B1.j) x (t1raw (eM.symm z)).hom)
          ((congrArg (EvenDOriginalBDRNormalTraceR57.lowerPoint B1)
            (eM.apply_symm_apply z)).symm.trans (hLower (eM.symm z))))
        (ht1raw (eM.symm z))
    eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).source qell
      (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction =
    eulerTrace C Y1 qell
      ((EvenDOriginalBDRNormalTraceR57.modelAction B1 Q1m skew.RG W1m
        cUModel cJModel hcUModel hcJModel).comp (eU.prodCongr eM).toMonoidHom))) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
        expected.hasFVar || expected.hasLooseBVars then
      throwError "Expected complete contract is not closed and clean"
    unless (← isDefEq info.type expected) do
      throwError "Actual theorem differs from complete SAME-model Euler contract"
    let expected ← instantiateMVars expected
    let actual ← instantiateMVars info.type
    let expectedSort ← inferType expected
    unless (← isDefEq expectedSort (mkSort .zero)) do
      throwError "Expected result is not Prop"
    for e in #[expected,actual,(← instantiateMVars expectedSort)] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Post-conversion complete contract is not closed and clean"
    logInfo m!"FEIT_EXACT_COMPLETE_TYPE_PASS {info.name} levels={info.levelParams}"

-- No reduction of the stored forall/let spine; all inputs share one actual context.
run_cmd do
  liftTermElabM do
    let required : Array Name := #[`K, `k, `D, `r, `F, `hpower, `hQuotient, `hProduct,
      `E, `cU, `hcU, `N, `L, `eN, `eL, `ell, `psiM, `hrestrict, `hpowerM, `A,
      `hReductive, `hParabolic, `hLevi, `hComplete, `hUnipotentRadical, `hPositive,
      `p, `hp, `C, `hSupport, `hIso, `qell, `eU, `eM, `hUpper, `hLower]
    let contexts : Array Name := #[`I, `skew, `B1, `Q1m, `W1m, `iRaw1trace,
      `hFactor1trace, `hSquare1trace, `hReg1, `Y1, `a1raw, `b1raw, `s1raw,
      `t1component, `t1raw, `cUModel, `cJModel, `cert, `ht1raw, `hcUModel, `hcJModel]
    let cleanOpen (label : String) (e : Expr) : MetaM Unit := do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasLooseBVars then
        throwError "Unclean open expression: {label}"
      let lctx ← getLCtx
      if (e.find? fun sub => match sub with
          | .fvar id => !lctx.contains id
          | _ => false).isSome then
        throwError "Foreign free variable: {label}"
    let rec visit (fuel : Nat) (e : Expr) (inputs : Array Expr)
        (names lets : Array Name) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Stored telescope exceeded128 visits"
      | fuel+1 =>
        match e with
        | .forallE n domain body bi =>
          cleanOpen "forall domain" domain
          if #[`hTrace, `hAction, `hRadical, `hConclusion, `hModelTrace].contains n then
            throwError "Unexpected outcome input {n}"
          logInfo m!"FEIT_DOMAIN index={inputs.size} name={n} binderInfo={repr bi}: {domain}"
          withLocalDecl n bi domain fun x =>
            visit fuel (body.instantiate1 x) (inputs.push x) (names.push n) lets
        | .letE n domain value body nondep =>
          cleanOpen "let domain" domain
          cleanOpen "let value" value
          logInfo m!"FEIT_CONTEXT index={lets.size} name={n} nondep={nondep}: {domain} := {value}"
          withLetDecl n domain value (nondep := nondep) fun x =>
            visit fuel (body.instantiate1 x) inputs names (lets.push n)
        | .mdata _ body => visit fuel body inputs names lets
        | _ =>
          cleanOpen "terminal" e
          unless e.isAppOfArity ``Eq 3 do throwError "Expected terminal equality"
          let .forallE _ pair codomain _ := e.getAppArgs[0]!
            | throwError "Expected equality of Euler functions"
          unless pair.isAppOfArity ``Prod 2 && codomain.isConstOf ``Complex do
            throwError "Expected domain N times L and complex codomain"
          unless inputs.size == 44 && lets == contexts do
            throwError "Stored44-binder/21-context spine differs from audited source prediction"
          for n in required do
            unless names.contains n do throwError "Missing original input {n}"
          let eType ← inferType e
          unless (← isDefEq eType (mkSort .zero)) do throwError "Terminal is not Prop"
          for x in inputs do
            let domain ← inferType x
            if (← isDefEq domain e) then throwError "Direct conclusion hypothesis: {domain}"
            cleanOpen "post-comparison input" (← instantiateMVars domain)
          cleanOpen "post-comparison terminal" (← instantiateMVars e)
          cleanOpen "post-comparison inferred type" (← instantiateMVars eType)
          logInfo m!"FEIT_NO_DIRECT_CONCLUSION_PASS inputs={inputs.size}"
          logInfo m!"FEIT_COUNTS forall={inputs.size} requiredNames={required.size} contexts={lets.size}"
          logInfo m!"FEIT_RESULT {e}"
    let info ← getConstInfo `Feit.TrialityVaryingModelEulerTraceR68.model_euler_trace
    visit 128 info.type #[] #[] #[]

-- One bounded raw VALUE walk. A saturated occurrence is positive evidence only.
-- Body is printed as a closed term above; loose binder subterms are not prettyprinted.
run_cmd do
  let target := `Feit.TrialityVaryingModelEulerTraceR68.model_euler_trace
  let .thmInfo info ← getConstInfo target | throwError "Missing selected theorem VALUE"
  let providers : Array (Name × Nat) := #[
    (`Feit.TrialityVaryingRawTraceR63.euler_trace, 40),
    (`Feit.TrialityVaryingActionReindexR63.action_reindex, 36)]
  let mut pending := [info.value]
  let mut seen : Array Name := #[]
  let mut visited : Std.HashSet ExprStructEq := {}
  let mut count : Nat := 0
  for _ in [:65536] do
    if providers.all (fun item => seen.contains item.1) then break
    match pending with
    | [] => break
    | e :: rest =>
      pending := rest
      count := count + 1
      let key : ExprStructEq := ⟨e⟩
      if visited.contains key then continue
      visited := visited.insert key
      for (provider, arity) in providers do
        if e.isAppOfArity provider arity && !seen.contains provider then
          seen := seen.push provider
          logInfo m!"FEIT_PROVIDER_SATURATED {provider} args={arity} rawPops={count} positiveOnly=true exactArgumentReview=sourceAndWholeBody"
      match e with
      | .app f a => pending := f :: a :: pending
      | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
      | .letE _ t v b _ => pending := v :: b :: t :: pending
      | .mdata _ b | .proj _ _ b => pending := b :: pending
      | _ => pure ()
  for (provider, _) in providers do
    unless seen.contains provider do
      throwError "Required saturated raw VALUE provider not observed within65536: {provider}"
  logInfo m!"FEIT_PROVIDER_PASS rawPops={count} pending={pending.length} cap=65536 duplicatePopsCharged=true"

-- Exhaustive target-module inventory, including every generated declaration.
run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityVaryingModelEulerTraceR68
  let some moduleIndex := environment.getModuleIdx? moduleName | throwError "Missing owned module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]? | throwError "Missing module data"
  let mut count : Nat := 0
  for target in moduleData.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial inventory declaration"
    if info.type.hasSorry || info.type.hasSyntheticSorry || info.type.hasMVar ||
        info.type.hasFVar || info.type.hasLooseBVars then throwError "Bad inventory TYPE {target}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing stored inventory VALUE {target}"
    if value.hasSorry || value.hasSyntheticSorry || value.hasMVar ||
        value.hasFVar || value.hasLooseBVars then throwError "Bad inventory VALUE {target}"
    let kind := match info with
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {target} kind={kind} typeAndValueClean=true"
    count := count+1
  logInfo m!"FEIT_INVENTORY_COUNT {count}"
