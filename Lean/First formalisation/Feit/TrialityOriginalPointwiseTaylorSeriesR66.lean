import Feit.TrialityOriginalFullCentralizerR58
import Feit.TrialityOriginalCoprimeOrdinaryR58

/-! The pointwise Taylor-series attachment at the SAME original parameter.
The dual parameter is constructed by the retained positive opposite-cycle API.
The original raw label and product character use the same lower coordinates.
The uniform Taylor input retains the fixed actual Published/dual dictionary
interpretation; no selected product-series membership is supplied.
The caller supplies its already constructed eL0 value, not a replacement map.
This slice does not prove the action/BDR comparison or the hRadical conclusion. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalPointwiseTaylorSeriesR66
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 GeneralReductiveDLSourceR57
open OriginalBDRActualTorusDataR57 OriginalBDRDesignatedSourceR57
open VirtualFiberProduct CyclicAutomorphismAmbient
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalLowerR47

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

section Parameter
variable {K k TD : Type} [Field K] [Fintype K] [Field k] [Algebra K k] [Group TD]
  (B0star : Model K k) (m : ℕ) (hmPositive : 0 < m)
  (LdualScheme : Grp (Over (Spec (CommRingCat.of k))))
  (psiLstar FLstar : End LdualScheme) (hDualPower : psiLstar ^ m = FLstar)
  (dualLevi : Subgroup TD) (FD : TD →* TD)
  (eTD : (base k ⟶ LdualScheme.X) ≃* dualLevi)
  (hTD_F : ∀ y, (eTD (pointEnd k FLstar y)).val = FD (eTD y).val)
  (eStar : B0star.M ≅ CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1))
  (hStar : B0star.sigmaM ≫ eStar.hom = eStar.hom ≫
    TrialityOriginalDualCycleR51.dualPhi k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar)

/-- The literal factorCast/cycleFixed/starTo projection of the original caller. -/
def firstProjection : fixedPoints k B0star.sigmaM →* fixedPoints k FLstar := by
  let hDualReturn : FLstar = TrialityOriginalRotatedPointsR51.originalF
      k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar := by
    change FLstar = (psiLstar ^ (m - 1 + 1) : End LdualScheme)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hmPositive)]
    exact hDualPower.symm
  let factorCast := MulEquiv.subgroupCongr (congrArg (fixedPoints k) hDualReturn)
  let cycleFixed := TrialityOriginalDualCycleR51.fixedEquiv
    k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar
    (by
      change (𝟙 LdualScheme) ≫ psiLstar = psiLstar ≫ (𝟙 LdualScheme)
      simp only [Category.id_comp, Category.comp_id])
  let starTo := FiniteModelFixedInclusionR12.fixedMap k eStar.hom
    B0star.sigmaM
    (TrialityOriginalDualCycleR51.dualPhi k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar)
    hStar
  exact factorCast.symm.toMonoidHom.comp (cycleFixed.symm.toMonoidHom.comp starTo)

/-- The constructed parameter projects back to the original t0, not a new class. -/
theorem original_parameter_projection (t0 : dualLevi) (hFt : FD t0.val = t0.val) :
    (eTD ((firstProjection B0star m hmPositive LdualScheme psiLstar FLstar
      hDualPower eStar hStar)
      (TrialityOriginalFullCentralizerR58.originalParameter B0star m hmPositive
        LdualScheme psiLstar FLstar hDualPower dualLevi FD eTD hTD_F eStar hStar
        t0 hFt).val).val).val = t0.val := by
  let tPoint : base k ⟶ LdualScheme.X := eTD.symm t0
  have htPoint : (eTD tPoint).val = t0.val :=
    congrArg Subtype.val (eTD.apply_symm_apply t0)
  have htPointFixed : pointEnd k FLstar tPoint = tPoint := by
    apply eTD.injective
    apply Subtype.ext
    rw [hTD_F, htPoint, hFt]
  let sFactor : fixedPoints k FLstar := ⟨tPoint, htPointFixed⟩
  let hDualReturn : FLstar = TrialityOriginalRotatedPointsR51.originalF
      k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar := by
    change FLstar = (psiLstar ^ (m - 1 + 1) : End LdualScheme)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hmPositive)]
    exact hDualPower.symm
  let factorCast := MulEquiv.subgroupCongr (congrArg (fixedPoints k) hDualReturn)
  let cycleFixed := TrialityOriginalDualCycleR51.fixedEquiv
    k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar
    (by
      change (𝟙 LdualScheme) ≫ psiLstar = psiLstar ≫ (𝟙 LdualScheme)
      simp only [Category.id_comp, Category.comp_id])
  let starTo := FiniteModelFixedInclusionR12.fixedMap k eStar.hom
    B0star.sigmaM
    (TrialityOriginalDualCycleR51.dualPhi k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar)
    hStar
  let sCycle := cycleFixed (factorCast sFactor)
  let parameterData := TrialityOriginalFullCentralizerR58.originalParameter B0star m hmPositive
    LdualScheme psiLstar FLstar hDualPower dualLevi FD eTD hTD_F eStar hStar t0 hFt
  have hStarBack : starTo parameterData.val = sCycle := by
    apply Subtype.ext
    exact parameterData.property
  have hFirst : firstProjection B0star m hmPositive LdualScheme psiLstar FLstar
      hDualPower eStar hStar parameterData.val = sFactor := by
    change factorCast.symm (cycleFixed.symm (starTo parameterData.val)) = sFactor
    calc
      _ = factorCast.symm (cycleFixed.symm sCycle) :=
        congrArg (fun z => factorCast.symm (cycleFixed.symm z)) hStarBack
      _ = sFactor := by simp only [sCycle, MulEquiv.symm_apply_apply]
  exact (congrArg (fun z : fixedPoints k FLstar => (eTD z.val).val) hFirst).trans htPoint
end Parameter

section Series
variable {K k S TD : Type} [Field K] [Fintype K] [Field k] [Algebra K k]
  [Group S] [Fintype S] [Group TD] [IsAlgClosed k]
  (B0 B1 B0star B1star : Model K k)
  (L : Grp (Over (Spec (CommRingCat.of k)))) (FL : End L)
  [Finite (fixedPoints k FL)]
  (psi : MulAut S) (H : Subgroup (Ambient psi))
  (E : Subgroup (Ambient psi ⧸ normal psi))
  (u : actualUpper (normal psi) E) (huH : (u : Ambient psi) ∈ H)
  (eLower : (normal psi).subgroupOf H ≃* fixedPoints k FL)
local notation "N" => normal psi
local notation "a" => action N E u
local notation "b" => lowerAction N H E u huH
local notation "hab" => lowerAction_val N H E u huH
local notation "M" => actualTorus N H E
local notation "RN" => EvenDOriginalAmbientFibreR44.normal a
local notation "RH" => EvenDOriginalAmbientFibreR44.lower a M b hab

local instance rawFinite : Finite ((actualNormal N E) ⋊[a] (complement N E u)) :=
  Finite.of_equiv ((actualNormal N E) × complement N E u) SemidirectProduct.equivProd.symm
local instance modelLowerFinite (B : Model K k) : Finite (fixedPoints k B.sigmaM) :=
  B.finiteLower

variable (eL0 : (EvenDOriginalAmbientFibreR44.normal
      (TrialityCoprimeOriginalComplementR45.action (CyclicAutomorphismAmbient.normal psi) E u)).subgroupOf
    (EvenDOriginalAmbientFibreR44.lower
      (TrialityCoprimeOriginalComplementR45.action (CyclicAutomorphismAmbient.normal psi) E u)
      (TrialityCoprimeOriginalComplementR45.actualTorus (CyclicAutomorphismAmbient.normal psi) H E)
      (TrialityCoprimeOriginalLowerR47.lowerAction (CyclicAutomorphismAmbient.normal psi) H E u huH)
      (TrialityCoprimeOriginalLowerR47.lowerAction_val (CyclicAutomorphismAmbient.normal psi) H E u huH)) ≃* fixedPoints k B0.sigmaM)
  (m : ℕ) (hmPositive : 0 < m)
  (LdualScheme : Grp (Over (Spec (CommRingCat.of k))))
  (psiLstar FLstar : End LdualScheme) (hDualPower : psiLstar ^ m = FLstar)
  (dualLevi : Subgroup TD) (FD : TD →* TD)
  (eTD : (base k ⟶ LdualScheme.X) ≃* dualLevi)
  (hTD_F : ∀ y, (eTD (pointEnd k FLstar y)).val = FD (eTD y).val)
  (eStar : B0star.M ≅ CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1))
  (hStar : B0star.sigmaM ≫ eStar.hom = eStar.hom ≫
    TrialityOriginalDualCycleR51.dualPhi k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar)
  (p : ℕ) [CharP k p] (hp : p.Prime)
  (Published : PublishedSource (F := K) (K := k))
  [instGmComm : IsCommMonObj (Gm k).X]
  (unitCoordinates : UnitCoordinates k) (rootsID : RootsOfUnityIdentification k p)
  (Tbase TbaseStar : Grp (Over (Spec (CommRingCat.of k))))
  [instTbaseComm : IsCommMonObj Tbase.X] [instTbaseStarComm : IsCommMonObj TbaseStar.X]
  (iTbase : Tbase ⟶ B0.M) (iTbaseStar : TbaseStar ⟶ B0star.M)
  (RootIndex DualRootIndex : Type) [Finite RootIndex] [Finite DualRootIndex]
  (Tfactor TfactorStar : Grp (Over (Spec (CommRingCat.of k))))
  [instTfactorStarComm : IsCommMonObj TfactorStar.X]
  (iFactor : Tfactor ⟶ L) (iFactorStar : TfactorStar ⟶ LdualScheme)
  (factorDelta : Characters k Tfactor ≃+ Cocharacters k TfactorStar)
  (factorTori : TorusFamily K k iFactor iFactorStar FL FLstar factorDelta p)
  (dict : CommonDualDictionary B0 B1 B0star B1star unitCoordinates
    Tbase TbaseStar iTbase iTbaseStar RootIndex DualRootIndex p)
  (primal : CommonParabolics B0 B1) (hDictPrimal : dict.primal = primal)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (hOriginalSeries : ∀ s : fixedPoints k FLstar,
    series (eTD s.val).val =
      rationalSeries Published unitCoordinates p rootsID factorDelta factorTori s)
  (hTaylor88 : ∀ s : fixedPoints k B0star.sigmaM,
    PrimeToPSemisimple (D := B0star) p s → ∀ theta : Irr (fixedPoints k FL),
    theta ∈ rationalSeries Published unitCoordinates p rootsID factorDelta factorTori
      (firstProjection B0star m hmPositive LdualScheme psiLstar FLstar hDualPower eStar hStar s) ↔
    pullbackIrr (eL0.symm.trans
      (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv psi H E u huH eLower)) theta ∈
      rationalSeries Published unitCoordinates p rootsID dict.roots.delta dict.tori s)
  (semisimple : Set TD)
  (hSemisimpleOrder : ∀ t ∈ semisimple, FD t = t →
    ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ t ^ n = 1)
  (GdualScheme : Grp (Over (Spec (CommRingCat.of k))))
  (iLstar : LdualScheme ⟶ GdualScheme) (psiGstar : End GdualScheme)
  (hDualRestrict : psiLstar ≫ iLstar = iLstar ≫ psiGstar)
  (hPsiGeometric : Function.Bijective (pointEnd k psiGstar))
  (eAmbient : (base k ⟶ GdualScheme.X) ≃* TD)
  (hLeviCoordinates : ∀ y, eAmbient (pointMap k iLstar y) = (eTD y).val)
  (eG : B0star.G ≅ CyclicEndomorphismFixedR8.product GdualScheme (m - 1 + 1))
  (hDualLeviSquare : (B0star.iM ≫ B0star.iP) ≫ eG.hom =
    eStar.hom ≫ HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (m - 1 + 1)) (fun _ => GdualScheme) (fun _ => LdualScheme) (fun _ => iLstar))
  (hCentralizerCriterion : TrialityOriginalFullCentralizerR58.GeometricCentralizerCriterion B0star p)

include hDictPrimal hp hOriginalSeries hTaylor88 hSemisimpleOrder
  hDualRestrict hPsiGeometric hLeviCoordinates hDualLeviSquare hCentralizerCriterion

/-- The original raw constituent reaches the product series at the SAME constructed
parameter. The only supplied membership is its original coprime-series premise. -/
theorem original_pointwise_series
    (t0 : dualLevi) (ht : t0.val ∈ semisimple) (hFt : FD t0.val = t0.val)
    (connected : Subgroup TD)
    (hconnected : Subgroup.centralizer ({t0.val} : Set TD) = connected)
    (hLevi : connected ≤ dualLevi)
    (beta : Irr ((EvenDOriginalAmbientFibreR44.normal
      (TrialityCoprimeOriginalComplementR45.action (CyclicAutomorphismAmbient.normal psi) E u)).subgroupOf
    (EvenDOriginalAmbientFibreR44.lower
      (TrialityCoprimeOriginalComplementR45.action (CyclicAutomorphismAmbient.normal psi) E u)
      (TrialityCoprimeOriginalComplementR45.actualTorus (CyclicAutomorphismAmbient.normal psi) H E)
      (TrialityCoprimeOriginalLowerR47.lowerAction (CyclicAutomorphismAmbient.normal psi) H E u huH)
      (TrialityCoprimeOriginalLowerR47.lowerAction_val (CyclicAutomorphismAmbient.normal psi) H E u huH))))
    (hbeta : beta ∈ TrialityOriginalCoprimeSourceR50.coprimeSeries
      psi H E u huH eLower (series t0.val)) :
    let s := (TrialityOriginalFullCentralizerR58.originalParameter B0star m hmPositive
      LdualScheme psiLstar FLstar hDualPower dualLevi FD eTD hTD_F eStar hStar t0 hFt).val
    pullbackIrr eL0.symm beta ∈
      rationalSeries Published unitCoordinates p rootsID dict.roots.delta dict.tori s := by
  let parameterData := TrialityOriginalFullCentralizerR58.originalParameter B0star m hmPositive
    LdualScheme psiLstar FLstar hDualPower dualLevi FD eTD hTD_F eStar hStar t0 hFt
  let dualParameter := parameterData.val
  have hCentralizerPair :=
    TrialityOriginalFullCentralizerR58.original_parameter_full_centralizer
      (F := K) (k := k) (TD := TD)
      (B0star := B0star) (m := m) (hmPositive := hmPositive)
      (LdualScheme := LdualScheme) (psiLstar := psiLstar) (FLstar := FLstar)
      (hDualPower := hDualPower) (dualLevi := dualLevi) (FD := FD)
      (eTD := eTD) (hTD_F := hTD_F) (eStar := eStar) (hStar := hStar)
      (GdualScheme := GdualScheme) (iLstar := iLstar) (psiGstar := psiGstar)
      (hDualRestrict := hDualRestrict) (hPsiGeometric := hPsiGeometric)
      (eAmbient := eAmbient) (hLeviCoordinates := hLeviCoordinates)
      (eG := eG) (hDualLeviSquare := hDualLeviSquare)
      (p := p) (hp := hp) (semisimple := semisimple) (hSemisimpleOrder := hSemisimpleOrder)
      (t0 := t0) (ht := ht) (hFt := hFt)
      (connected := connected) (hconnected := hconnected) (hLevi := hLevi)
      (hCentralizerCriterion := hCentralizerCriterion)
  have hSemisimple : PrimeToPSemisimple (D := B0star) p dualParameter := hCentralizerPair.1
  let qL := TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv psi H E u huH eLower
  let piL := eL0.symm.trans qL
  let theta0 := TrialityOriginalCoprimeSourceR50.originalLabel psi H E u huH eLower beta
  let beta0 := pullbackIrr eL0.symm beta
  have hTheta0 : pullbackIrr qL.symm beta = theta0 :=
    TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv_label psi H E u huH eLower beta
  have hBeta0 : beta0 = pullbackIrr piL theta0 := by
    calc
      beta0 = pullbackIrr piL (pullbackIrr qL.symm beta) := by
        apply Irr.ext
        intro z
        simp only [beta0, pullbackIrr_apply, piL, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      _ = pullbackIrr piL theta0 := congrArg (pullbackIrr piL) hTheta0
  have hThetaOriginal : theta0 ∈ series t0.val := hbeta
  have hParameter : (eTD ((firstProjection B0star m hmPositive LdualScheme psiLstar FLstar
      hDualPower eStar hStar) dualParameter).val).val = t0.val :=
    original_parameter_projection B0star m hmPositive LdualScheme psiLstar FLstar hDualPower
      dualLevi FD eTD hTD_F eStar hStar t0 hFt
  have hThetaProjected : theta0 ∈ rationalSeries Published unitCoordinates p rootsID
      factorDelta factorTori
      (firstProjection B0star m hmPositive LdualScheme psiLstar FLstar hDualPower eStar hStar dualParameter) := by
    have hSeriesAt := hOriginalSeries
      (firstProjection B0star m hmPositive LdualScheme psiLstar FLstar hDualPower eStar hStar dualParameter)
    rw [hParameter] at hSeriesAt
    exact hSeriesAt ▸ hThetaOriginal
  have hProduct := (hTaylor88 dualParameter hSemisimple theta0).mp hThetaProjected
  change beta0 ∈ rationalSeries Published unitCoordinates p rootsID dict.roots.delta dict.tori dualParameter
  exact Eq.mpr
    (congrArg (fun gamma : Irr (fixedPoints k B0.sigmaM) =>
      gamma ∈ rationalSeries Published unitCoordinates p rootsID dict.roots.delta dict.tori dualParameter)
      hBeta0) hProduct
end Series
end Feit.TrialityOriginalPointwiseTaylorSeriesR66
