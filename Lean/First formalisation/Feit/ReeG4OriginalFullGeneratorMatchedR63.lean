import Feit.ReeG4OriginalMatchedConclusionR63
import Feit.ReeOriginalFullGeneratorPresentationR63

/-! The original pointwise Ree matched conclusion with its full-generator
presentation constructed internally. The SAME corrected D.psi, geometry,
character and series are retained; hL is explicitly on the constructed phi.
The actual rational norm witness remains original application data, not a new
published input. No raw/radical/matched outcome is supplied or reproved. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators
namespace Feit.ReeG4OriginalFullGeneratorMatchedR63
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

/-- Construct the full field-generator presentation and apply the already
proved original matched conclusion on exactly the same dependent inputs. -/
theorem exists_original_relation
  {F0 k : Type} [Field F0] [Fintype F0] [Field k] [Algebra F0 k]
  [IsAlgClosed k] [Algebra.IsAlgebraic F0 k] [CharP k 2]
  (D : Data k) (F : End D.G)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (E : ParabolicData (F := F0) D F hQuotient)
  (i : E.M ⟶ D.G) [Mono i.hom.hom]
  (hF : E.sigmaM ≫ i = i ≫ F)
  (h : base k ⟶ D.G.X) (hf : pointEnd k F h = h)
  (wordLength : ℕ) (hpower : D.psi ^ (wordLength + 1) = F)
  [Fintype (fixedPoints k F)]
  (gamma sigmaPrime : End D.G) (r m d : ℕ)
  (hm : 0 < m) (hd : 0 < d) (hmr : m ∣ r) (hdm : d ∣ m)
  (hReturn : gamma ^ r = F)
  (hDomain : FiniteModelSteinbergR11.Domain F0 k D.G gamma)
  (a : base k ⟶ D.G.X) (hfa : pointEnd k F a = a)
  (hSeriesConj : (GroupSchemeImageNormalizerR8.innerHom k D.G a).conj
    (gamma ^ (r / m)) = sigmaPrime)
  (hSelected : D.psi = sigmaPrime ^ (m / d))
  (chi : Irr (fixedPoints k F)) (hWord : wordLength + 1 = d) :
  let phi0 := FiniteModelFixedActionR12.fixedAut k D.G F0 gamma F
    (FiniteModelFixedActionR12.commute_of_power k D.G gamma F r hReturn) hDomain
  ∀ (A0 : G2OriginalIsolatedOddR29.FieldRecognition phi0 r)
    (hCard : Nat.card (CyclicCharacterStabilizerR12.stabilizer phi0 chi) = d),
  let sigmaBase := (GroupSchemeImageNormalizerR8.innerHom k D.G a).conj gamma
  let hSigmaCommute := FiniteModelFixedActionR12.commute_of_power k D.G sigmaBase F r
    (ReeOriginalRationalInnerFixedActionR63.inner_conj_return
      k D.G gamma F r hReturn a hfa)
  let hSigmaDomain := FiniteModelSteinbergConjugateR11.domain_conjugate
    F0 k D.G gamma hDomain (GroupSchemeImageNormalizerR8.innerHom k D.G a)
  let phi := FiniteModelFixedActionR12.fixedAut k D.G F0
    sigmaBase F hSigmaCommute hSigmaDomain
  ∀ (hL : Subgroup.map
    ((phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))).toMonoidHom)
    (MonoidHom.range (conjugatedFixedMap k i E.sigmaM F hF h hf)) =
    MonoidHom.range (conjugatedFixedMap k i E.sigmaM F hF h hf))
  (P : PublishedSource (F := F0) (K := k))
  (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
  (hLevi : E.iM ≫ E.iP = conjugatedInclusion k i h)
  (hBackground : AlgebraicFppfBackgroundR56.Statement)
  (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (hSource : ConstructionInput P)
  (C : PublishedCompactSupport k 2) (ell : CoefficientPrime 2)
  (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
  (hOrdinary : OrdinaryInput P C) (hInt : IntegerTraceInput C)
  (correctionPoint : base k ⟶ D.G.X) (psiL : End E.M)
  (hLang : h⁻¹ * pointEnd k D.psi h = correctionPoint)
  (hCorrectedLevi : psiL ≫ i =
    i ≫ (GroupSchemeInnerEndR12.innerEnd k D.G correctionPoint * D.psi))
  (hpowerL : psiL ^ (wordLength + 1) = E.sigmaM)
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
    rw [hLevi]
    exact GroupSchemeConjugatedFixedInclusionR12.conjugatedInclusion_intertwines
      k i psiL D.psi correctionPoint h hLang hCorrectedLevi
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
  intro phi0 A0 hCard sigmaBase hSigmaCommute hSigmaDomain phi
  intro hL P hBrauer hProduct hLevi hBackground hDescent hOrbit
    hSource C ell hSupport hIso hOrdinary hInt correctionPoint
    psiL hLang hCorrectedLevi hpowerL Aconst Avary hProdReductive hConstParabolic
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
  have hPresentation := ReeOriginalFullGeneratorPresentationR63.original_presentation
    D gamma F sigmaPrime r m d wordLength hm hd hmr hdm hReturn hDomain
    a hfa hSeriesConj hSelected chi hWord A0 hCard
  obtain ⟨⟨hFieldRecognition⟩, hOrder, hCardPrime, hSelectedScheme, hWordLength⟩ := hPresentation
  have hPhi : phi = FiniteModelFixedActionR12.fixedAut k D.G F0
      sigmaBase F hSigmaCommute hSigmaDomain := rfl
  exact ReeG4OriginalMatchedConclusionR63.exists_original_relation
      D F hQuotient E i hF h hf wordLength hpower phi chi hL P r hFieldRecognition hBrauer hProduct hLevi hBackground hDescent
      hOrbit hSource C ell hSupport hIso hOrdinary hInt sigmaBase hSigmaCommute hSigmaDomain hPhi
      hSelectedScheme hWordLength correctionPoint psiL hLang hCorrectedLevi hpowerL Aconst Avary
      hProdReductive hConstParabolic hVaryParabolic hProdLevi hConstComplete hVaryComplete hConstRadical
      hVaryRadical hProdPositive Vconst jconst hjconst qImage hImageSquare hImageInjective GstarScheme
      LstarScheme iLstar psiGstar FStar psiLstar FLstar hRestrictStar hFstar hDualPowerG hDualPower
      sOriginal hOriginalCentralizer B0star B1star dualCommon eStarG eStar hStarG hStar hStarInclusion
      hPsiGeometric hOriginalPrimeToTwo hCentralizerCriterion unitCoordinates rootsID Tbase TbaseStar
      iTbase iTbaseStar RootIndex DualRootIndex hPrimalLeviReductive hDualLeviReductive hPrimalBaseTorus
      hDualBaseTorus sigmaT sigmaTstar hStableT hStableTstar actualRoots hFrobeniusTranspose
      hFirstParabolics hSecondParabolics hCommonLevi productTori Tfactor TfactorStar iFactor iFactorStar
      factorDelta factorTori originalSeries hOriginalSeries hTaylor88 hNormalComparisonDomain
      hNatDimension0 hNatDimension1 sign fieldExponent hFieldPositive hT hS hSigned hSeries hCovariance
      hGalois

end Feit.ReeG4OriginalFullGeneratorMatchedR63
