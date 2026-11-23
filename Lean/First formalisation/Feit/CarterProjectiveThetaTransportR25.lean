import Feit.CarterProjectiveCompositionR24
import Feit.CarterAssociatedThetaTransportR17

/-! Raw theta covariance between the same original carriers. Two uniform
nonzero composition coefficients give one nonzero rational ratio before all
inputs; no square root or scalar-one covariance is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterProjectiveThetaTransportR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterMovingRankOneR15
open CarterOffGammaRawReverseR15 CarterThetaCoefficientReturnR14
open CarterPairPositiveSignsR16
open RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem theta_transport {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w v : D.W) (hw : C.imageSimple w J = K) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hpair : pairStabilizes C J rho v)
    (hsign : ∀ i ∈ Gamma C hgeo longest J rho,
      b.IsPos (C.act w i) ↔ b.IsPos i)
    (a m : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v)
    : ∃ c : ℚ, c ≠ 0 ∧
      ∀ f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho,
        theta (K := ℂ) (C.radical b K) (a : G)
            (theta (K := ℂ) (C.radical b J) (m : G) f.val) =
          (c : ℂ) • theta (K := ℂ) (C.radical b K)
            ((a : G) * (m : G) * (a : G)⁻¹)
            (theta (K := ℂ) (C.radical b K) (a : G) f.val) := by
  obtain ⟨cL, hcL, hleft⟩ := CarterProjectiveCompositionR24.exists_theta_comp C hBN hroot hgeo
    longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J J K hJ hJ hK w v hw hpair.1 a m ha hm rho hirr hcusp (by
      intro beta hbeta hp hn
      rw [Gamma_lift_eq_of_pair C hBN hroot hgeo longest J rho v hpair m hm] at hbeta
      exact (hn ((hsign beta hbeta).mpr hp)).elim)
  have hconj : C.imageSimple (w * v * w⁻¹) K = K :=
    (CarterMovingPairStabilizerR15.imageSimple_conjugate_iff C w v J K hw).mpr hpair.1
  have hqa : QuotientGroup.mk' (D.B.subgroupOf D.N) (a * m * a⁻¹) =
      w * v * w⁻¹ := by
    rw [map_mul, map_mul, map_inv, ha, hm]
  obtain ⟨cR, hcR, hright⟩ := CarterProjectiveCompositionR24.exists_theta_comp C hBN hroot hgeo
    longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J K K hJ hK hK (w * v * w⁻¹) w hconj hw (a * m * a⁻¹) a hqa ha
    rho hirr hcusp (by
      intro beta hbeta hp _
      have hc : C.act w (C.act w⁻¹ beta) = beta :=
        CarterGalleryRootCertificatesR14.rootAction_inv_cancel P C.rootWeyl w beta
      have hGamma : C.act w⁻¹ beta ∈ Gamma C hgeo longest J rho := by
        apply (CarterOriginalWordNormalizationR15.Gamma_lift_iff
          C hBN hroot hgeo longest J K w hw a ha rho (C.act w⁻¹ beta)).mp
        rwa [hc]
      apply (hsign (C.act w⁻¹ beta) hGamma).mp
      rwa [hc])
  refine ⟨cL / cR, div_ne_zero hcL hcR, ?_⟩
  have hcRC : (cR : ℂ) ≠ 0 := by exact_mod_cast hcR
  intro f
  have hr : theta (K := ℂ) (C.radical b K)
      ((a : G) * (m : G) * (a : G)⁻¹)
      (theta (K := ℂ) (C.radical b K) (a : G) f.val) =
      (cR : ℂ) • theta (K := ℂ) (C.radical b K) ((a : G) * (m : G)) f.val := by
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel,
      mul_one] using hright f
  rw [hleft f, hr]
  simp only [smul_smul, Rat.cast_div, div_mul_cancel₀ _ hcRC]

end Feit.CarterProjectiveThetaTransportR25
