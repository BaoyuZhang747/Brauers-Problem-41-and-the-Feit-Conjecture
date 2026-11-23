import Feit.ReeG4OriginalFullGeneratorMatchedR63
import Feit.ReeOriginalNormSelectedConstructionR63

/-! The original Ree conclusion after one retained exact-norm construction.
The SAME correction chooses D.psi and every later dependent original datum.
Selected powers, the before-conjugation Levi square, and selected-action
stability are derived internally. No normalized witness, selected outcome,
or conclusion-returning continuation is an input. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators
namespace Feit.ReeG4OriginalNormMatchedR66
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeConjugatedFixedInclusionR12 CyclicAutomorphismAmbient
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open GeneralReductiveDLSourceR57 ClassicalCompactSupportInterfaceR8
open ExceptionalProperLeviOriginalConclusionR34
open AlgebraicHomogeneousQuotientStatementR8
open OriginalBDRActualTorusDataR57 OriginalBDRDesignatedSourceR57

-- Reuse the three existing value-backed instance declarations. Their original
-- registrations were local; no old helper or proof is reconstructed here.
attribute [local instance] ReeG4OriginalRadicalApplicationR59.overFiniteLimits
attribute [local instance] ReeG4OriginalRadicalApplicationR59.groupFiniteLimits
attribute [local instance] ReeG4OriginalRadicalApplicationR59.originalLowerFinite

open ReeOriginalNormSelectedConstructionR63
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemeNormTransportR12

/-- Transport only subgroup image stability on the actual rational fixed group. -/
private theorem selected_range_transport
    {k : Type} [Field k] (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
    (L : Subgroup (fixedPoints k F)) (alpha beta : MulAut (fixedPoints k F))
    (heq : alpha = beta) (hStable : L.map alpha.toMonoidHom = L) :
    L.map beta.toMonoidHom = L := by
  cases heq
  exact hStable

/-- Derive the selected fixed-group actor from the same scheme-power equality. -/
private theorem selected_fixedAut_eq_pow
    (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
    (G : Grp (Over (Spec (CommRingCat.of k))))
    (psi sigma F : End G) (hPsi : Commute F psi) (hSigma : Commute F sigma)
    (hDPsi : FiniteModelSteinbergR11.Domain K k G psi)
    (hDSigma : FiniteModelSteinbergR11.Domain K k G sigma)
    (n : Nat) (hSelected : psi = sigma ^ n) :
    fixedAut k G K psi F hPsi hDPsi = (fixedAut k G K sigma F hSigma hDSigma) ^ n := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  exact (fixedAut_val k G K psi F hPsi hDPsi x).trans
    ((congrArg (fun z : End G => pointEnd k z x.val) hSelected).trans
      (FiniteModelFixedPowerR12.fixedAut_pow_val K k G sigma F hSigma hDSigma n x).symm)

-- Scalar sampling only; no reset, normalization, expression printing or recovery.
elab "reeNormCostR66 " label:str : tactic => do
  let hbCtx ← readThe Lean.Core.Context
  let hbNow ← IO.getNumHeartbeats
  let used := hbNow - hbCtx.initHeartbeats
  let remaining := hbCtx.maxHeartbeats - used
  liftM (m := IO) do
    let ms ← IO.monoMsNow
    IO.eprintln s!"FEIT_ACTION_COST {label.getString} raw_init={hbCtx.initHeartbeats} raw_used={used} raw_max={hbCtx.maxHeartbeats} raw_remaining={remaining} mono_ms={ms}"
    (← IO.getStderr).flush

-- Construct only the reviewed application of an existing theorem, then check it.
-- This elaborator never injects a declaration or changes the checking options.
elab "reeNormCheckedParentR66 " f0:ident k0:ident : tactic => do
  unless (← Lean.Elab.Tactic.getGoals).length == 1 do
    Lean.throwError "Ree checked parent requires exactly one goal"
  Lean.Elab.Tactic.withMainContext do
    let env ← Lean.getEnv
    let opts ← Lean.getOptions
    unless env.header.trustLevel == 0 do
      Lean.throwError "Ree checked parent requires trust level zero"
    if Lean.debug.skipKernelTC.get opts then
      Lean.throwError "Ree checked parent requires kernel checking"
    if Lean.Elab.async.get opts then
      Lean.throwError "Ree checked parent requires synchronous checking"
    unless f0.getId == `F0 && k0.getId == `k do
      Lean.throwError "Ree checked parent requires the original F0 and k"
    let parentName := ``Feit.ReeG4OriginalMatchedConclusionR63.exists_original_relation
    let .thmInfo info ← Lean.getConstInfo parentName
      | Lean.throwError "Ree checked parent must be the retained theorem"
    unless info.levelParams.isEmpty do
      Lean.throwError "Ree checked parent has unexpected universe parameters"
    let lctx ← Lean.getLCtx
    let localArg (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      let some decl := lctx.findFromUserName? name
        | Lean.throwError "Ree checked parent is missing local {name}"
      return Lean.mkFVar decl.fvarId
    let some originalData := lctx.findFromUserName? `D0
      | Lean.throwError "Ree checked parent is missing original D0"
    let originalInstance (stx : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      let e ← Lean.Elab.Tactic.withoutRecover <|
        Lean.Elab.Tactic.elabTerm stx none
      let e ← Lean.instantiateMVars e
      let e ← Lean.Meta.withReducible <| Lean.Meta.whnf e
      let .fvar id := e
        | Lean.throwError "Ree initial instance did not resolve to an existing local"
      let some decl := lctx.find? id
        | Lean.throwError "Ree initial instance is outside the original context"
      unless decl.binderInfo == .instImplicit do
        Lean.throwError "Ree initial instance is not an original instance parameter"
      unless decl.index < originalData.index do
        Lean.throwError "Ree initial instance is not before the original D0 parameter"
      return e
    let fieldF0 ← originalInstance (← `(term| (inferInstance : Field $f0)))
    let fintypeF0 ← originalInstance (← `(term| (inferInstance : Fintype $f0)))
    let fieldk ← originalInstance (← `(term| (inferInstance : Field $k0)))
    let algebra ← originalInstance (← `(term| (inferInstance : Algebra $f0 $k0)))
    let algClosed ← originalInstance (← `(term| (inferInstance : IsAlgClosed $k0)))
    let algebraic ← originalInstance
      (← `(term| (inferInstance : Algebra.IsAlgebraic $f0 $k0)))
    let charP ← originalInstance (← `(term| (inferInstance : CharP $k0 2)))
    let argF0 ← localArg `F0
    let argk ← localArg `k
    let mut args : Array Lean.Expr :=
      #[argF0, argk, fieldF0, fintypeF0, fieldk, algebra, algClosed, algebraic, charP]
    let remaining : Array Lean.Name := #[
      `D, `F, `hQuotient, `E, `i, `instSelectedMono,
      `hF, `h, `hf, `wordLength, `hpower, `instSelectedFintype,
      `phi, `chi, `hL, `P, `r, `hFieldRecognition,
      `hBrauer, `hProduct, `hLevi, `hBackground, `hDescent, `hOrbit,
      `hSource, `C, `ell, `hSupport, `hIso, `hOrdinary,
      `hInt, `sigmaBase, `hSigmaCommute, `hSigmaDomain, `hPhi, `hSelectedScheme,
      `hWordLength, `correctionPoint, `psiL, `hLang, `hCorrectedLevi, `hpowerL,
      `Aconst, `Avary, `hProdReductive, `hConstParabolic, `hVaryParabolic, `hProdLevi,
      `hConstComplete, `hVaryComplete, `hConstRadical, `hVaryRadical, `hProdPositive, `Vconst,
      `jconst, `hjconst, `qImage, `hImageSquare, `hImageInjective, `GstarScheme,
      `LstarScheme, `iLstar, `instOriginalPre0, `psiGstar, `FStar, `psiLstar,
      `FLstar, `hRestrictStar, `hFstar, `hDualPowerG, `hDualPower, `sOriginal,
      `hOriginalCentralizer, `B0star, `B1star, `dualCommon, `eStarG, `eStar,
      `hStarG, `hStar, `hStarInclusion, `hPsiGeometric, `hOriginalPrimeToTwo, `hCentralizerCriterion,
      `instGmComm, `unitCoordinates, `rootsID, `Tbase, `TbaseStar, `instTbaseComm,
      `instTbaseStarComm, `iTbase, `iTbaseStar, `RootIndex, `DualRootIndex, `instFiniteRootIndex,
      `instFiniteDualRootIndex, `hPrimalLeviReductive, `hDualLeviReductive, `hPrimalBaseTorus, `hDualBaseTorus, `sigmaT,
      `sigmaTstar, `hStableT, `hStableTstar, `actualRoots, `hFrobeniusTranspose, `hFirstParabolics,
      `hSecondParabolics, `hCommonLevi, `productTori, `Tfactor, `TfactorStar, `instTfactorStarComm,
      `iFactor, `iFactorStar, `factorDelta, `factorTori, `originalSeries, `hOriginalSeries,
      `hTaylor88, `hNormalComparisonDomain, `hNatDimension0, `hNatDimension1, `sign, `fieldExponent,
      `hFieldPositive, `hT, `hS, `hSigned, `hSeries, `hCovariance,
      `hGalois]
    for name in remaining do
      args := args.push (← localArg name)
    unless args.size == 142 do
      Lean.throwError "Ree checked parent has an unexpected argument count"
    let application := Lean.mkAppN (Lean.mkConst parentName []) args
    if application.hasMVar || application.hasSorry || application.hasSyntheticSorry then
      Lean.throwError "Ree checked parent contains an unresolved or placeholder expression"
    -- checkedAssign alone does not check types: both checks below are mandatory.
    Lean.Meta.check application
    let applicationType ← Lean.Meta.inferType application
    let target ← (← Lean.Elab.Tactic.getMainGoal).getType
    unless (← Lean.Meta.isDefEq applicationType target) do
      Lean.throwError "Ree checked parent does not have the actual target type"
    Lean.Elab.Tactic.closeMainGoal `reeNormCheckedParentR66 application

set_option maxHeartbeats 600000 in
/-- Use one original normalization, then the retained full-generator matched
conclusion on its actual selected geometry and explicit original tail data. -/
theorem exists_original_relation
  {F0 k : Type} [Field F0] [Fintype F0] [Field k] [Algebra F0 k]
  [IsAlgClosed k] [Algebra.IsAlgebraic F0 k] [CharP k 2]
  (D0 : Data k) (F : End D0.G)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (E0 : ParabolicData (F := F0) D0 F hQuotient)
  (gamma : End D0.G) (r m d : ℕ)
  (hm : 0 < m) (hd : 0 < d) (hmr : m ∣ r) (hdm : d ∣ m)
  (hReturn : gamma ^ r = F)
  (hDomain : FiniteModelSteinbergR11.Domain F0 k D0.G gamma)
  [Fintype (fixedPoints k F)] (chi : Irr (fixedPoints k F)) :
  let phi0 := fixedAut k D0.G F0 gamma F
    (commute_of_power k D0.G gamma F r hReturn) hDomain
  ∀ (A0 : G2OriginalIsolatedOddR29.FieldRecognition phi0 r)
    (hCard : Nat.card (CyclicCharacterStabilizerR12.stabilizer phi0 chi) = d),
  let hQuotientPositive : 0 < r / m := by
    letI : Finite (MulAut (fixedPoints k F)) :=
      Finite.of_injective (fun f : MulAut (fixedPoints k F) => (f : _ → _))
        DFunLike.coe_injective
    have hr : 0 < r := by simpa only [A0.order] using (orderOf_pos phi0)
    exact Nat.div_pos (Nat.le_of_dvd hr hmr) hm
  let sigma0 := gamma ^ (r / m)
  let hRoot : sigma0 ^ m = F := by
    change (gamma ^ (r / m)) ^ m = F
    rw [← pow_mul, Nat.div_mul_cancel hmr, hReturn]
  let hDomain0 := FiniteModelSteinbergPowerR11.domain_power
    F0 k D0.G gamma hDomain (r / m) hQuotientPositive
  ∀ (tau0 : End E0.M)
    (hDomainH : FiniteModelSteinbergR11.Domain F0 k E0.M E0.sigmaM)
    (hLangStatement : FiniteModelSteinbergGeneralR11.LangStatement)
    (y0 : fixedPoints k F)
    (hTau : tau0 ≫ originalInclusion D0 F hQuotient E0 =
      originalInclusion D0 F hQuotient E0 ≫ (innerEnd k D0.G y0.val * sigma0))
    (Pnorm : Subgroup (Ambient
      (fixedAut k D0.G F0 sigma0 F
        (commute_of_power k D0.G sigma0 F m hRoot) hDomain0)))
    (hWordNorm : (⟨y0, generatorAut
      (fixedAut k D0.G F0 sigma0 F
        (commute_of_power k D0.G sigma0 F m hRoot) hDomain0)⟩ :
      Ambient (fixedAut k D0.G F0 sigma0 F
        (commute_of_power k D0.G sigma0 F m hRoot) hDomain0)) ∈ Pnorm)
    (hInnerNorm : ∀ z : fixedPoints k F,
      (SemidirectProduct.inl z : Ambient
        (fixedAut k D0.G F0 sigma0 F
          (commute_of_power k D0.G sigma0 F m hRoot) hDomain0)) ∈ Pnorm →
        z ∈ (fixedMap k (originalInclusion D0 F hQuotient E0) E0.sigmaM F
          (originalInclusion_fixed D0 F hQuotient E0)).range),
  let W := chosenNormalization D0 F hQuotient E0 sigma0 tau0 m hRoot
    hDomainH hDomain0 hLangStatement y0 hTau Pnorm hWordNorm hInnerNorm
  let b := W.val.1
  let hNorm := W.val.2
  let sigmaPrime := innerEnd k D0.G
    (pointMap k (originalInclusion D0 F hQuotient E0) b * y0.val) * sigma0
  let psiL := (innerEnd k E0.M b * tau0) ^ (m / d)
  let D := selectedData D0 (sigmaPrime ^ (m / d))
  let E := selectedParabolic D0 F hQuotient E0 (sigmaPrime ^ (m / d))
  let instSelectedUpper : Finite (fixedPoints (G := D.G) k F) := E.finiteUpper
  let instSelectedLower : Finite (fixedPoints k E.sigmaM) := E.finiteLower
  let i : E.M ⟶ D.G := originalInclusion D0 F hQuotient E0
  let hF : E.sigmaM ≫ i = i ≫ F := originalInclusion_fixed D0 F hQuotient E0
  let instSelectedMono : Mono i.hom.hom := originalInclusion_mono D0 F hQuotient E0
  let hGeometry :
      ∃ (hPower : D.psi ^ d = F) (hPowerL : psiL ^ d = E.sigmaM),
        D.psi = sigmaPrime ^ (m / d) ∧
        E.iM ≫ E.iP = conjugatedInclusion k i 1 ∧
        (1 : base k ⟶ D.G.X)⁻¹ * pointEnd k D.psi 1 = 1 ∧
        psiL ≫ i = i ≫ (innerEnd k D.G 1 * D.psi) ∧
        (conjugatedFixedMap k i E.sigmaM F hF 1 (map_one (pointEnd k F))).range.map
          (fixedAut k D.G F0 D.psi F (commute_of_power k D.G D.psi F d hPower)
            (FiniteModelSteinbergRootR12.domain_root F0 k D.G D.psi F d hd
              hPower E.positiveFrobenius)).toMonoidHom =
          (conjugatedFixedMap k i E.sigmaM F hF 1 (map_one (pointEnd k F))).range :=
    selected_geometry D0 F hQuotient E0 sigma0 tau0 m hRoot
      hDomainH hDomain0 hLangStatement y0 hTau Pnorm hWordNorm hInnerNorm d hd hdm
  let hPowerD : D.psi ^ d = F := Classical.choose hGeometry
  let hPowerL : psiL ^ d = E.sigmaM := Classical.choose (Classical.choose_spec hGeometry)
  let hGeometryFacts := Classical.choose_spec (Classical.choose_spec hGeometry)
  let wordLength := d - 1
  let hWord : wordLength + 1 = d := Nat.sub_add_cancel hd
  let hpower : D.psi ^ (wordLength + 1) = F := by
    simpa only [hWord] using hPowerD
  let hpowerL : psiL ^ (wordLength + 1) = E.sigmaM := by
    simpa only [hWord] using hPowerL
  let h : base k ⟶ D.G.X := 1
  let hf : pointEnd k F h = h := map_one (pointEnd k F)
  let correctionPoint : base k ⟶ D.G.X := 1
  let hSelected : D.psi = sigmaPrime ^ (m / d) := hGeometryFacts.1
  let hLevi : E.iM ≫ E.iP = conjugatedInclusion k i h := hGeometryFacts.2.1
  let hLang : h⁻¹ * pointEnd k D.psi h = correctionPoint := hGeometryFacts.2.2.1
  let hCorrectedLevi : psiL ≫ i = i ≫ (innerEnd k D.G correctionPoint * D.psi) :=
    hGeometryFacts.2.2.2.1
  let a := hNorm⁻¹
  let hfa : pointEnd k F a = a :=
    (map_inv (pointEnd k F) hNorm).trans
      (congrArg (fun z : base k ⟶ D.G.X => z⁻¹) W.property.2.2.2.2.1)
  let hInner : innerHom k D.G a = (innerHom k D.G hNorm).symm :=
    map_inv (innerHom k D.G) hNorm
  let hSeriesConj : (innerHom k D.G a).conj (gamma ^ (r / m)) = sigmaPrime :=
    (congrArg (fun u : Aut D.G => u.conj sigma0) hInner).trans W.property.2.2.2.2.2
  let sigmaBase := (innerHom k D.G a).conj gamma
  let hSigmaCommute := commute_of_power k D.G sigmaBase F r
    (ReeOriginalRationalInnerFixedActionR63.inner_conj_return
      k D.G gamma F r hReturn a hfa)
  let hSigmaDomain := FiniteModelSteinbergConjugateR11.domain_conjugate
    F0 k D.G gamma hDomain (innerHom k D.G a)
  let phi := fixedAut k D.G F0 sigmaBase F hSigmaCommute hSigmaDomain
  let hPresentation :
      Nonempty (G2OriginalIsolatedOddR29.FieldRecognition phi r) ∧
      orderOf phi = r ∧
      Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi) = d ∧
      D.psi = sigmaBase ^
        (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)) ∧
      wordLength + 1 = Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi) :=
    ReeOriginalFullGeneratorPresentationR63.original_presentation
      D gamma F sigmaPrime r m d wordLength hm hd hmr hdm hReturn hDomain
      a hfa hSeriesConj hSelected chi hWord A0 hCard
  let hSelectedScheme : D.psi = sigmaBase ^
      (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)) :=
    hPresentation.2.2.2.1
  let hActor : fixedAut k D.G F0 D.psi F
      (commute_of_power k D.G D.psi F d hPowerD)
      (FiniteModelSteinbergRootR12.domain_root F0 k D.G D.psi F d hd
        hPowerD E.positiveFrobenius) =
      phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)) :=
    selected_fixedAut_eq_pow F0 k D.G D.psi sigmaBase F
      (commute_of_power k D.G D.psi F d hPowerD) hSigmaCommute
      (FiniteModelSteinbergRootR12.domain_root F0 k D.G D.psi F d hd
        hPowerD E.positiveFrobenius) hSigmaDomain
      (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
      hSelectedScheme
  let hL :=
    selected_range_transport D.G F
      (MonoidHom.range (conjugatedFixedMap k i E.sigmaM F hF h hf))
      (fixedAut k D.G F0 D.psi F
        (commute_of_power k D.G D.psi F d hPowerD)
        (FiniteModelSteinbergRootR12.domain_root F0 k D.G D.psi F d hd
          hPowerD E.positiveFrobenius))
      (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))
      hActor hGeometryFacts.2.2.2.2
  ∀ (P : PublishedSource (F := F0) (K := k))
  (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
  (hBackground : AlgebraicFppfBackgroundR56.Statement)
  (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (hSource : ConstructionInput P)
  (C : PublishedCompactSupport k 2) (ell : CoefficientPrime 2)
  (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
  (hOrdinary : OrdinaryInput P C) (hInt : IntegerTraceInput C)
  (Aconst : Feit.EvenDOriginalProductModelsR58.ImageParabolics
    D (Fin (wordLength + 1)) (fun _ => 0) E.M (E.iM ≫ E.iP))
  (Avary : Feit.EvenDOriginalProductModelsR58.ImageParabolics
    D (Fin (wordLength + 1)) (fun a => a.val) E.M (E.iM ≫ E.iP))
  (hProdReductive : Feit.GeneralReductiveDLSourceR57.Reductive k
    (∏ᶜ fun _ : Fin (wordLength + 1) => D.G))
  (hConstParabolic : Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety k (∏ᶜ Aconst.P))
  (hVaryParabolic : Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety k (∏ᶜ Avary.P))
  (hProdLevi : Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety k
    (∏ᶜ fun _ : Fin (wordLength + 1) => E.M))
  (hConstComplete : Feit.GeneralReductiveDLSourceR57.CompleteQuotient
    (Feit.EvenDOriginalProductModelsR58.parabolicQuotient Aconst hQuotient).quotient)
  (hVaryComplete : Feit.GeneralReductiveDLSourceR57.CompleteQuotient
    (Feit.EvenDOriginalProductModelsR58.parabolicQuotient Avary hQuotient).quotient)
  (hConstRadical : Feit.GeneralReductiveDLSourceR57.IsUnipotentRadical
    (Feit.HomogeneousQuotientFiniteProductR8.inclusion k (Fin (wordLength + 1))
      Aconst.P (fun _ => D.U) Aconst.iU))
  (hVaryRadical : Feit.GeneralReductiveDLSourceR57.IsUnipotentRadical
    (Feit.HomogeneousQuotientFiniteProductR8.inclusion k (Fin (wordLength + 1))
      Avary.P
      (fun a : Fin (wordLength + 1) => (Feit.EvenDTrialityVaryingImagesR55.image D a.val).J)
      Avary.iU))
  (hProdPositive : Feit.FiniteModelSteinbergR11.Domain F0 k
    (∏ᶜ fun _ : Fin (wordLength + 1) => D.G)
    (Feit.HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (wordLength + 1))
      (fun _ => D.G) (fun _ => D.G)
      (Feit.HomogeneousQuotientSkewWordR8.predecessor wordLength)
      (Feit.HomogeneousQuotientSkewWordR8.ambientStep
        k wordLength D.G (Iso.refl D.G) D.psi)))
  (Vconst : Grp (Over (Spec (CommRingCat.of k))))
  (jconst : Vconst ⟶ (∏ᶜ fun _ : Fin (wordLength + 1) => D.G))
  (hjconst : IsClosedImmersion jconst.hom.hom.left)
  (qImage : (∏ᶜ fun _ : Fin (wordLength + 1) => D.U) ⟶ Vconst)
  (hImageSquare : qImage ≫ jconst =
    Feit.HomogeneousQuotientFiniteProductR8.inclusion k (Fin (wordLength + 1))
      (fun _ => D.G) (fun _ => D.U) (fun _ => D.i) ≫
        Feit.SkewGroupSchemeFixedR8.skewEnd D.G (1 : Aut D.G) D.psi (wordLength + 1))
  (hImageInjective : Function.Injective qImage.hom.hom.left.appTop)

  -- Fixed actual original dual group and its toral Levi, with corrected positive
  -- dual endomorphisms. No inverse isogeny or triality graph automorphism appears.
  (GstarScheme LstarScheme : Grp (Over (Spec (CommRingCat.of k))))
  (iLstar : LstarScheme ⟶ GstarScheme) [Mono iLstar.hom.hom]
  (psiGstar FStar : End GstarScheme) (psiLstar FLstar : End LstarScheme)
  (hRestrictStar : psiLstar ≫ iLstar = iLstar ≫ psiGstar)
  (hFstar : FLstar ≫ iLstar = iLstar ≫ FStar)
  (hDualPowerG : psiGstar ^ (wordLength + 1) = FStar)
  (hDualPower : psiLstar ^ (wordLength + 1) = FLstar)
  (sOriginal : fixedPoints k FStar)
  (hOriginalCentralizer :
    Subgroup.centralizer ({sOriginal.val} : Set (base k ⟶ GstarScheme.X)) =
      (Feit.GroupSchemeNormTransportR12.pointMap k iLstar).range)

  -- These are the designated two dual parabolic Models corresponding to the
  -- primal constant/varying products. Actual root/coroot correspondence and
  -- common Levi identification are mandatory fixed-source domains, not proved
  -- by declaring these binders. The full dictionary is attached after reeB0/B1.
  (B0star B1star : Feit.GeneralReductiveDLSourceR57.Model F0 k)
  (dualCommon : Feit.OriginalBDRDesignatedSourceR57.CommonParabolics B0star B1star)
  (eStarG : B0star.G ≅ Feit.CyclicEndomorphismFixedR8.product GstarScheme (wordLength + 1))
  (eStar : B0star.M ≅ Feit.CyclicEndomorphismFixedR8.product LstarScheme (wordLength + 1))
  (hStarG : B0star.sigma ≫ eStarG.hom = eStarG.hom ≫
    Feit.TrialityOriginalDualCycleR51.dualPhi
      k wordLength GstarScheme (1 : Aut GstarScheme) psiGstar)
  (hStar : B0star.sigmaM ≫ eStar.hom = eStar.hom ≫
    Feit.TrialityOriginalDualCycleR51.dualPhi
      k wordLength LstarScheme (1 : Aut LstarScheme) psiLstar)
  (hStarInclusion : (B0star.iM ≫ B0star.iP) ≫ eStarG.hom =
    eStar.hom ≫ Feit.HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (wordLength + 1)) (fun _ => GstarScheme) (fun _ => LstarScheme) (fun _ => iLstar))
  (hPsiGeometric : Function.Bijective (pointEnd k psiGstar))
  (hOriginalPrimeToTwo : ∃ n : ℕ, 0 < n ∧ Nat.Coprime n 2 ∧ sOriginal.val ^ n = 1)
  (hCentralizerCriterion : TrialityOriginalFullCentralizerR58.GeometricCentralizerCriterion B0star 2),
  let reePsi := phi ^ (orderOf phi /
    Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
  let reeL := (conjugatedFixedMap k i E.sigmaM F hF h hf).range
  let reeN := CyclicAutomorphismAmbient.normal reePsi
  let reeH := CyclicLiftQuotientR14.carrier reePsi reeL 1
  let hReeLeviSquare : psiL ≫ (E.iM ≫ E.iP) = (E.iM ≫ E.iP) ≫ D.psi := by
    exact
      (congrArg (fun q : E.M ⟶ D.G => psiL ≫ q) hLevi).trans
        ((GroupSchemeConjugatedFixedInclusionR12.conjugatedInclusion_intertwines
          k i psiL D.psi correctionPoint h hLang hCorrectedLevi).trans
          (congrArg (fun q : E.M ⟶ D.G => q ≫ D.psi) hLevi).symm)
  let reeLeviInclusion := E.iM ≫ E.iP

  let reeB0 := Feit.EvenDOriginalProductModelsR58.constantProductModel (F := F0)
    D wordLength E.M reeLeviInclusion psiL hReeLeviSquare F E.sigmaM hpower hpowerL
    Aconst hQuotient hProdReductive hConstParabolic hProdLevi hConstComplete
    hConstRadical hProdPositive
    Vconst jconst hjconst qImage hImageSquare hImageInjective

  let reeB1 := Feit.EvenDOriginalProductModelsR58.varyingProductModel (F := F0)
    D wordLength E.M reeLeviInclusion psiL hReeLeviSquare F E.sigmaM hpower hpowerL
    Avary hQuotient hProdReductive hVaryParabolic hProdLevi hVaryComplete
    hVaryRadical hProdPositive

  let reePrimal := Feit.EvenDOriginalProductCommonR58.commonParabolics (F := F0)
    D wordLength E.M reeLeviInclusion psiL hReeLeviSquare F E.sigmaM hpower hpowerL
    Aconst Avary hQuotient hProdReductive hConstParabolic hVaryParabolic
    hProdLevi hConstComplete hVaryComplete hConstRadical hVaryRadical
    hProdPositive Vconst jconst hjconst qImage hImageSquare hImageInjective
  let hReeUpperPower : D.psi ^ (wordLength + 1) = F ≫ (Iso.refl D.G).hom :=
    hpower.trans (Category.comp_id F).symm
  let hReeLowerPowerScheme :
      psiL ^ (wordLength + 1) = E.sigmaM ≫ (Iso.refl E.M).hom :=
    hpowerL.trans (Category.comp_id E.sigmaM).symm

  -- B0's sigma and sigmaM are literally these predecessor/ambientStep maps.
  -- Iso.refl is used exactly as in the accepted ProductModels constructor.
  let reeFactorUpper : fixedPoints k F ≃* fixedPoints k reeB0.sigma :=
    HomogeneousSkewFixedPointsR8.fixedIso k wordLength D.G
      (Iso.refl D.G) D.psi F hReeUpperPower
  let reeFactorLower : fixedPoints k E.sigmaM ≃* fixedPoints k reeB0.sigmaM :=
    HomogeneousSkewFixedPointsR8.fixedIso k wordLength E.M
      (Iso.refl E.M) psiL E.sigmaM hReeLowerPowerScheme
  let reeRangeLower := ReeG4OriginalRawOrdinaryR58.lowerCoordinates reePsi reeL hL
  let reeOriginalLower := ReeOriginalNormalizedOrdinaryR58.originalLowerEquiv
    D F hQuotient E i hF h hf
  let reeUpperCoordinates : reeN ≃* fixedPoints k reeB0.sigma :=
    (CyclicAutomorphismAmbient.normalEquiv reePsi).symm.trans reeFactorUpper
  let reeLowerCoordinates : reeN.subgroupOf reeH ≃* fixedPoints k reeB0.sigmaM :=
    (reeRangeLower.trans reeOriginalLower).trans reeFactorLower
  let reeStarPoint := GroupSchemeNormTransportR12.pointMap k iLstar
  let reeDualLevi := reeStarPoint.range
  let hReeStarInjective : Function.Injective reeStarPoint := by
    intro x y hxy
    exact (cancel_mono iLstar.hom.hom).mp hxy
  let reeTD : (base k ⟶ LstarScheme.X) ≃* reeDualLevi :=
    MonoidHom.ofInjective hReeStarInjective
  let reeDualAmbient := MulEquiv.refl (base k ⟶ GstarScheme.X)
  let reeFD := GroupSchemeFixedPointActionR8.pointEnd k FStar

  let hReeTD_F (y : base k ⟶ LstarScheme.X) :
      (reeTD (pointEnd k FLstar y)).val = reeFD (reeTD y).val := by
    change reeStarPoint (pointEnd k FLstar y) = reeFD (reeStarPoint y)
    exact GroupSchemeNormTransportR12.point_intertwines
      k iLstar FLstar FStar hFstar y
  let hReeLeviCoordinates (y : base k ⟶ LstarScheme.X) :
      reeDualAmbient (GroupSchemeNormTransportR12.pointMap k iLstar y) =
        (reeTD y).val := by
    exact (MonoidHom.ofInjective_apply hReeStarInjective).symm

  let hReeParameterInLevi : sOriginal.val ∈ reeDualLevi := by
    change sOriginal.val ∈ (GroupSchemeNormTransportR12.pointMap k iLstar).range
    rw [← hOriginalCentralizer]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
  let reeT0 : reeDualLevi := ⟨sOriginal.val, hReeParameterInLevi⟩
  let hReeT0Fixed : reeFD reeT0.val = reeT0.val := sOriginal.property
  let reeFactorCoordinates := reeRangeLower.trans reeOriginalLower
  let reePiL : fixedPoints k reeB0.sigmaM ≃* fixedPoints k E.sigmaM :=
    reeFactorLower.symm

  let hReeSPointValue : reeStarPoint (reeTD.symm reeT0) = sOriginal.val :=
    MonoidHom.apply_ofInjective_symm hReeStarInjective reeT0
  let hReeSPointFixed : pointEnd k FLstar (reeTD.symm reeT0) = reeTD.symm reeT0 := by
    apply hReeStarInjective
    exact (GroupSchemeNormTransportR12.point_intertwines
      k iLstar FLstar FStar hFstar (reeTD.symm reeT0)).trans
        ((congrArg (pointEnd k FStar) hReeSPointValue).trans
          (sOriginal.property.trans hReeSPointValue.symm))
  let reeSFactor : fixedPoints k FLstar := ⟨reeTD.symm reeT0, hReeSPointFixed⟩

  let hReeDualReturn : FLstar = TrialityOriginalRotatedPointsR51.originalF
      k wordLength LstarScheme (1 : Aut LstarScheme) psiLstar := by
    change FLstar = (psiLstar ^ (wordLength + 1) : End LstarScheme)
    exact hDualPower.symm
  let reeFactorCast := MulEquiv.subgroupCongr
    (congrArg (fixedPoints k) hReeDualReturn)
  let reeCycleFixed := TrialityOriginalDualCycleR51.fixedEquiv
    k wordLength LstarScheme (1 : Aut LstarScheme) psiLstar
    (by
      change (𝟙 LstarScheme) ≫ psiLstar = psiLstar ≫ (𝟙 LstarScheme)
      simp only [Category.id_comp, Category.comp_id])
  let reeStarTo := FiniteModelFixedInclusionR12.fixedMap k eStar.hom
    B0star.sigmaM
    (TrialityOriginalDualCycleR51.dualPhi
      k wordLength LstarScheme (1 : Aut LstarScheme) psiLstar) hStar
  let reePiStar : fixedPoints k B0star.sigmaM →* fixedPoints k FLstar :=
    reeFactorCast.symm.toMonoidHom.comp
      (reeCycleFixed.symm.toMonoidHom.comp reeStarTo)
  ∀ [instGmComm : IsCommMonObj (Gm k).X]
    (unitCoordinates : UnitCoordinates k) (rootsID : RootsOfUnityIdentification k 2)
    (Tbase TbaseStar : Grp (Over (Spec (CommRingCat.of k))))
    [instTbaseComm : IsCommMonObj Tbase.X] [instTbaseStarComm : IsCommMonObj TbaseStar.X]
    (iTbase : Tbase ⟶ reeB0.M) (iTbaseStar : TbaseStar ⟶ B0star.M)
    (RootIndex DualRootIndex : Type) [instFiniteRootIndex : Finite RootIndex]
    [instFiniteDualRootIndex : Finite DualRootIndex]
    (hPrimalLeviReductive : Reductive k reeB0.M)
    (hDualLeviReductive : Reductive k B0star.M)
    (hPrimalBaseTorus : MaximalTorus (iTbase ≫ reeB0.iM ≫ reeB0.iP))
    (hDualBaseTorus : MaximalTorus (iTbaseStar ≫ B0star.iM ≫ B0star.iP))
    (sigmaT : End Tbase) (sigmaTstar : End TbaseStar)
    (hStableT : sigmaT ≫ iTbase = iTbase ≫ reeB0.sigmaM)
    (hStableTstar : sigmaTstar ≫ iTbaseStar = iTbaseStar ≫ B0star.sigmaM)
    (actualRoots : DualRootData unitCoordinates
      (iTbase ≫ reeB0.iM ≫ reeB0.iP) (iTbaseStar ≫ B0star.iM ≫ B0star.iP)
      RootIndex DualRootIndex)
    (hFrobeniusTranspose : ∀ c : Characters k Tbase,
      actualRoots.delta (Additive.ofMul (sigmaT ≫ Additive.toMul c)) =
        Additive.ofMul (Additive.toMul (actualRoots.delta c) ≫ sigmaTstar))
    (hFirstParabolics : ∀ a : RootIndex,
      RootIn (actualRoots.primal.groups a) reeB0.iP ↔
        RootIn (actualRoots.dual.groups (actualRoots.roots a)) B0star.iP)
    (hSecondParabolics : ∀ a : RootIndex,
      RootIn (actualRoots.primal.groups a) (reeB1.iP ≫ reePrimal.upper.hom) ↔
        RootIn (actualRoots.dual.groups (actualRoots.roots a)) (B1star.iP ≫ dualCommon.upper.hom))
    (hCommonLevi : ∀ a : RootIndex,
      RootIn (actualRoots.primal.groups a) (reeB0.iM ≫ reeB0.iP) ↔
        RootIn (actualRoots.dual.groups (actualRoots.roots a)) (B0star.iM ≫ B0star.iP))
    (productTori : TorusFamily F0 k iTbase iTbaseStar
      reeB0.sigmaM B0star.sigmaM actualRoots.delta 2)
    (Tfactor TfactorStar : Grp (Over (Spec (CommRingCat.of k))))
    [instTfactorStarComm : IsCommMonObj TfactorStar.X]
    (iFactor : Tfactor ⟶ E.M) (iFactorStar : TfactorStar ⟶ LstarScheme)
    (factorDelta : Characters k Tfactor ≃+ Cocharacters k TfactorStar)
    (factorTori : TorusFamily F0 k iFactor iFactorStar E.sigmaM FLstar factorDelta 2)
    (originalSeries : fixedPoints k FStar → Set (Irr (fixedPoints k E.sigmaM)))
    (hOriginalSeries : ∀ s : fixedPoints k FLstar,
      originalSeries (FiniteModelFixedInclusionR12.fixedMap k iLstar FLstar FStar hFstar s) =
        rationalSeries P unitCoordinates 2 rootsID factorDelta factorTori s),
  let dict : OriginalBDRDesignatedSourceR57.CommonDualDictionary
      reeB0 reeB1 B0star B1star unitCoordinates Tbase TbaseStar
      iTbase iTbaseStar RootIndex DualRootIndex 2 :=
    { primal := reePrimal
      dual := dualCommon
      primalLeviReductive := hPrimalLeviReductive
      dualLeviReductive := hDualLeviReductive
      primalTorus := hPrimalBaseTorus
      dualTorus := hDualBaseTorus
      sigmaT := sigmaT
      sigmaTstar := sigmaTstar
      stableT := hStableT
      stableTstar := hStableTstar
      roots := actualRoots
      frobeniusTranspose := hFrobeniusTranspose
      firstParabolics := hFirstParabolics
      secondParabolics := hSecondParabolics
      commonLevi := hCommonLevi
      tori := productTori }
  let reeSeries : Set (Irr (reeN.subgroupOf reeH)) := fun theta =>
    originalSeries sOriginal
      (VirtualFiberProduct.pullbackIrr reeFactorCoordinates.symm theta)
  let reeInduction := ReeG4OriginalRawOrdinaryR58.originalInduction
    D F hQuotient E i hF h hf wordLength hpower phi chi hL P
  ∀ (hTaylor88 : ∀ s : fixedPoints k B0star.sigmaM,
      PrimeToPSemisimple 2 s → ∀ beta : Irr (fixedPoints k E.sigmaM),
      rationalSeries P unitCoordinates 2 rootsID factorDelta factorTori (reePiStar s) beta ↔
        rationalSeries P unitCoordinates 2 rootsID dict.roots.delta dict.tori s
          (VirtualFiberProduct.pullbackIrr reePiL beta))
    (hNormalComparisonDomain : ∀ s : fixedPoints k B0star.sigmaM,
      ∀ Q0 : QuotientData k reeB0.G reeB0.U (reeB0.iU ≫ reeB0.iP),
      ∀ Q1 : QuotientData k reeB1.G reeB1.U (reeB1.iU ≫ reeB1.iP),
        NormalComparisonInput P C unitCoordinates rootsID reeB0 reeB1 B0star B1star
          Tbase TbaseStar iTbase iTbaseStar RootIndex DualRootIndex dict s Q0 Q1)
    (hNatDimension0 : ∀ Q : QuotientData k reeB0.G reeB0.U (reeB0.iU ≫ reeB0.iP),
      let Y := (P.variety reeB0 Q).obj
      LocallyOfFiniteType Y.hom → QuasiCompact Y.hom → Nonempty Y.left →
        ∃ d : ℕ, topologicalKrullDim Y.left = (d : WithBot ℕ∞))
    (hNatDimension1 : ∀ Q : QuotientData k reeB1.G reeB1.U (reeB1.iU ≫ reeB1.iP),
      let Y := (P.variety reeB1 Q).obj
      LocallyOfFiniteType Y.hom → QuasiCompact Y.hom → Nonempty Y.left →
        ∃ d : ℕ, topologicalKrullDim Y.left = (d : WithBot ℕ∞))
    (sign : ℕ) (fieldExponent : ℕ) (hFieldPositive : 0 < fieldExponent)
    (hT : Nat.card (fixedPoints k E.sigmaM) = Nat.pow (Nat.pow 2 fieldExponent - 1) 2)
    (hS : Nat.card (fixedPoints k F) =
      Nat.pow (Nat.pow 2 fieldExponent) 12 * (Nat.pow (Nat.pow 2 fieldExponent) 6 + 1) *
        (Nat.pow (Nat.pow 2 fieldExponent) 4 - 1) *
        (Nat.pow (Nat.pow 2 fieldExponent) 3 + 1) * (Nat.pow 2 fieldExponent - 1))
    (hSigned : ∃! theta : Irr (reeN.subgroupOf reeH), theta ∈ reeSeries ∧
      ∀ n, normalCharacter reePsi chi n =
        ((-1 : cyclotomicClosure)^sign * reeInduction theta.closureValue n : ℂ))
    (hSeries : ∀ (a : reeH) (theta : Irr (reeN.subgroupOf reeH)), theta ∈ reeSeries →
      Irr.domainConjugate (conjugationAction (reeN.subgroupOf reeH) a) theta ∈ reeSeries)
    (hCovariance : ∀ (a : reeH) (theta : Irr (reeN.subgroupOf reeH)), theta ∈ reeSeries → ∀ n : reeN,
      reeInduction (Irr.domainConjugate (conjugationAction (reeN.subgroupOf reeH) a) theta).closureValue n =
        reeInduction theta.closureValue (conjugationAction reeN a.val n))
    (hGalois : ∀ theta : Irr (reeN.subgroupOf reeH), theta ∈ reeSeries →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : reeN),
        reeInduction (fun m => tau (theta.closureValue m)) n =
          tau (reeInduction theta.closureValue n)),
    Nonempty (CyclotomicMatchedPairRealization (fixedPoints k F)
      chi.realization (characterStabilizer chi)) := by
  reeNormCostR66 "REE_00_PROOF_ENTRY"
  intro phi0 A0 hCard hQuotientPositive sigma0 hRoot hDomain0
    tau0 hDomainH hLangStatement y0 hTau Pnorm hWordNorm hInnerNorm
    W b hNorm sigmaPrime psiL D E instSelectedUpper instSelectedLower i hF instSelectedMono hGeometry
    hPowerD hPowerL hGeometryFacts wordLength hWord hpower hpowerL h hf
    correctionPoint hSelected hLevi hLang hCorrectedLevi a hfa hInner hSeriesConj
    sigmaBase hSigmaCommute hSigmaDomain phi hPresentation hSelectedScheme hActor hL
  intro P hBrauer hProduct hBackground hDescent hOrbit
    hSource C ell hSupport hIso hOrdinary hInt Aconst Avary hProdReductive hConstParabolic
    hVaryParabolic hProdLevi hConstComplete hVaryComplete hConstRadical hVaryRadical hProdPositive Vconst
    jconst hjconst qImage hImageSquare hImageInjective GstarScheme LstarScheme iLstar
    instOriginalPre0 psiGstar FStar psiLstar FLstar hRestrictStar hFstar hDualPowerG
    hDualPower sOriginal hOriginalCentralizer B0star B1star dualCommon eStarG eStar
    hStarG hStar hStarInclusion hPsiGeometric hOriginalPrimeToTwo hCentralizerCriterion
  intro reePsi reeL reeN reeH hReeLeviSquare reeLeviInclusion reeB0
    reeB1 reePrimal hReeUpperPower hReeLowerPowerScheme reeFactorUpper reeFactorLower reeRangeLower
    reeOriginalLower reeUpperCoordinates reeLowerCoordinates reeStarPoint reeDualLevi hReeStarInjective reeTD
    reeDualAmbient reeFD hReeTD_F hReeLeviCoordinates hReeParameterInLevi reeT0 hReeT0Fixed
    reeFactorCoordinates reePiL hReeSPointValue hReeSPointFixed reeSFactor hReeDualReturn reeFactorCast
    reeCycleFixed reeStarTo reePiStar instGmComm unitCoordinates rootsID Tbase
    TbaseStar instTbaseComm instTbaseStarComm iTbase iTbaseStar RootIndex DualRootIndex
    instFiniteRootIndex instFiniteDualRootIndex hPrimalLeviReductive hDualLeviReductive hPrimalBaseTorus hDualBaseTorus sigmaT
    sigmaTstar hStableT hStableTstar actualRoots hFrobeniusTranspose hFirstParabolics hSecondParabolics
    hCommonLevi productTori Tfactor TfactorStar instTfactorStarComm iFactor iFactorStar
    factorDelta factorTori originalSeries hOriginalSeries dict reeSeries reeInduction
    hTaylor88 hNormalComparisonDomain hNatDimension0 hNatDimension1 sign fieldExponent hFieldPositive
    hT hS hSigned hSeries hCovariance hGalois
  reeNormCostR66 "REE_01_AFTER_INTROS_BEFORE_PARENT"
  letI instSelectedFintype : Fintype (fixedPoints (G := D.G) k F) :=
    (inferInstance : Fintype (fixedPoints (G := D0.G) k F))
  obtain ⟨hFieldRecognition⟩ := hPresentation.1
  have hWordLength := hPresentation.2.2.2.2
  have hPhi : phi = FiniteModelFixedActionR12.fixedAut k D.G F0
      sigmaBase F hSigmaCommute hSigmaDomain := rfl
  reeNormCheckedParentR66 F0 k
  reeNormCostR66 "REE_05_AFTER_PARENT_RETURN"

end Feit.ReeG4OriginalNormMatchedR66
