import Feit.CarterProjectiveCoefficientScalarR25
import Feit.CarterExtremeOriginalQuadraticR17

/-! A positive extreme Gamma ray has its positive quadratic on the ORIGINAL
induced carrier, for the SAME supplied coefficient unit. The adapted base,
associated representation equivalence, target support scalar and target
standard-wall quadratic are all derived. No quadratic is an input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterProjectiveExtremeQuadraticR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterOriginalPositiveConjugateR16
open ParabolicLeviProjectionR13 RadicalAverageTranslationR14

private theorem normalization_pullback
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (E : Module.End ℂ V) (E' : Module.End ℂ W)
    (s c : ℂ) (hs : s ≠ 0) (hc : c ≠ 0)
    (hline : e.toLinearMap.comp ((s • E).comp e.symm.toLinearMap) = c • E')
    (t : ℂ × ℚ) (ht : PositiveNormalization E' t) :
    ∃ r : ℂ × ℚ, PositiveNormalization E r := by
  let Phi := e.conjAlgEquiv ℂ
  have hline' : Phi (s • E) = c • E' := hline
  let a := (t.1 / c) * s
  have ha : a ≠ 0 := mul_ne_zero (div_ne_zero ht.1 hc) hs
  have hv : Phi (a • E) = t.1 • E' := by
    calc
      Phi (a • E) = Phi ((t.1 / c) • (s • E)) := by rw [smul_smul]
      _ = (t.1 / c) • Phi (s • E) := map_smul Phi _ _
      _ = t.1 • E' := by rw [hline', smul_smul, div_mul_cancel₀ _ hc]
  refine ⟨(a, t.2), ha, ht.2.1, ?_⟩
  apply Phi.injective
  simpa only [map_mul, map_add, map_smul, map_one, hv] using ht.2.2

private theorem normalization_pullback_unscaled
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (E : Module.End ℂ V) (E' : Module.End ℂ W)
    (c : ℂ) (hc : c ≠ 0)
    (hline : e.toLinearMap.comp (E.comp e.symm.toLinearMap) = c • E')
    (t : ℂ × ℚ) (ht : PositiveNormalization E' t) :
    ∃ r : ℂ × ℚ, PositiveNormalization E r := by
  apply normalization_pullback e E E' 1 c one_ne_zero hc _ t ht
  simpa only [one_smul] using hline

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

private theorem standard_positive {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (J : Finset I) (hJ : J ⊆ b.support) (alpha : I)
    (hbase : insert alpha J ⊆ b.support) (haJ : alpha ∉ J)
    (v : D.W) (hv : v = wall C longest b J alpha) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hpair : pairStabilizes C J rho v)
    (hunequal : unequalRankOneDegrees C hgeo b J alpha hbase rho)
    (S : (Module.End ℂ (Fin d → ℂ))ˣ)
    (hS : ∀ (l : C.levi J) (x : Fin d → ℂ),
      S.val (rho (inverseLeviAction (C.levi J) (C.representative v)
        (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot J rho v hpair)
          l) x) = rho l (S.val x)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
      rho (C.representative v)
      (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot J rho v hpair)
      S.val hS
    ∃ t : ℂ × ℚ, PositiveNormalization E.toLinearMap t := by
  subst v
  letI : Representation.IsIrreducible rho := hirr
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
    rho (C.representative (wall C longest b J alpha))
    (CarterPairCoefficientR15.representative_mem_normalizer
      C hBN hroot J rho (wall C longest b J alpha) hpair) S.val hS
  obtain ⟨chi, psi, hdeg, c, hc, hq, hquad⟩ :=
    CarterBasePositiveQuadraticR16.exists_positive_rescaling
      C hBN hproduct hcomm hroot hgeo pin longest htwo b J hJ alpha hbase haJ
      rho hcusp hpair hunequal S hS
  let q : ℚ := (psi.degree : ℚ) / (chi.degree : ℚ)
  refine ⟨(c, q), hc, hq, ?_⟩
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  have hvalue := congrArg (fun A => (A f).val x) hquad
  change c • (E (c • E f)).val x =
    (((psi.degree : ℂ) / (chi.degree : ℂ)) - 1) • (c • (E f).val x) +
      ((psi.degree : ℂ) / (chi.degree : ℂ)) • f.val x at hvalue
  change c • (E (c • E f)).val x =
    ((q : ℂ) - 1) • (c • (E f).val x) + (q : ℂ) • f.val x
  simpa only [q, Rat.cast_div, Rat.cast_natCast] using hvalue

theorem exists_positive_normalization {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J : Finset I) (hJ : J ⊆ b.support) (base : P.Base) (alpha : I)
    (haJ : alpha ∉ J) (hbase : insert alpha J ⊆ base.support)
    (v : D.W) (hv : v = wall C longest base J alpha) (hsquare : v ^ 2 = 1)
    {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hpair : pairStabilizes C J rho v)
    (hunequal : unequalRankOneDegrees C hgeo base J alpha hbase rho)
    (hext : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest J rho) (relativeRoot C J alpha))
    (S0 : (Module.End ℂ (Fin d → ℂ))ˣ)
    (hS0 : ∀ (l : C.levi J) (x : Fin d → ℂ),
      S0.val (rho (inverseLeviAction (C.levi J) (C.representative v)
        (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1)
          l) x) = rho l (S0.val x))
    :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
      rho (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1)
      S0.val hS0
    ∃ t : ℂ × ℚ, PositiveNormalization E.toLinearMap t := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  have hGamma : alpha ∈ Gamma C hgeo longest J rho :=
    ⟨haJ, base, hbase, hv ▸ hsquare, hv ▸ hpair, hunequal⟩
  obtain ⟨beta, hbeta, hbetasign⟩ :=
    CarterExtremeAdaptedBaseR17.exists_adapted_base
      C hBN hroot hgeo longest J hJ rho alpha hGamma hext
  obtain ⟨w, hwbeta, hK, hasimple, haK, hbetawall, hsign⟩ :=
    CarterAdaptedBaseCoordinatesR17.exists_standard_coordinates C hgeo longest beta J
      (fun _ hj => hbeta (Finset.mem_insert_of_mem hj)) alpha
      (hbeta (Finset.mem_insert_self _ _)) haJ rho hbetasign
  let K := C.imageSimple w J
  let n := C.lift w
  have hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w := C.lift_quotient w
  let rho' := transportedRho C J K (n : G)
    (inverse_levi_mem C hBN hroot J K w rfl n hn) rho
  let v' := w * v * w⁻¹
  have hstandard : insert (C.act w alpha) K ⊆ b.support :=
    Finset.insert_subset_iff.mpr ⟨hasimple, hK⟩
  have hwall : v' = wall C longest b K (C.act w alpha) := by
    have h := CarterAssociatedRankOneR17.wall_standard_conjugate
      C longest base J K w rfl alpha hbase hstandard
    rw [← hv] at h
    exact h.symm
  have hdegrees : unequalRankOneDegrees C hgeo b K (C.act w alpha) hstandard rho' :=
    (CarterAssociatedRankOneR17.unequalRankOneDegrees_standard_iff
      C hBN hroot hgeo base J K w rfl alpha hbase hstandard n hn rho).mpr hunequal
  have hirr' : Representation.IsIrreducible rho' :=
    (CarterTransportedIrreducibleR15.transportedRho_isIrreducible_iff
      C hBN hroot J K w rfl n hn rho).mpr hirr
  have hcusp' : Cuspidal C K rho' :=
    CarterTransportedCuspidalR15.transportedRho_cuspidal
      C hBN hroot hproduct hcomm (standardGeometry C hgeo)
      J K hJ hK w rfl n hn rho hcusp
  obtain ⟨hp, c0, hc0, e, he, hi, S, hS, hSp, hne, c, hc, hline⟩ :=
    CarterProjectiveCoefficientScalarR25.exists_nonzero_scalar_conjugate
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
      J K hJ hK w v rfl n hn rho hirr hcusp hpair hsign S0 hS0
  obtain ⟨t, ht⟩ := standard_positive C hBN hroot hgeo longest htwo pin hproduct hcomm
    K hK (C.act w alpha) hstandard haK v' hwall rho' hirr' hcusp' hp hdegrees S hS
  exact normalization_pullback_unscaled e.toLinearEquiv _ _ c hc hline t ht

end Feit.CarterProjectiveExtremeQuadraticR25
