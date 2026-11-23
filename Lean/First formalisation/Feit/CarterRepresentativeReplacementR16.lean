import Feit.CoinducedRepresentativeReplacementR16
import Feit.CarterArbitraryMovingThetaR15

/-! Replace a gallery lift by an arbitrary lift in the SAME normalizer coset.
The torus defect, its transported source matrix and the middle landing are
derived from the original data; no multiplicative section is used. -/
noncomputable section
namespace Feit.CarterRepresentativeReplacementR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterRepresentativeDefectR15
open CarterThetaCoefficientReturnR14 RadicalAverageTranslationR14
open ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_torus_factor_between (A a : D.N)
    (heq : QuotientGroup.mk' (D.B.subgroupOf D.N) A =
      QuotientGroup.mk' (D.B.subgroupOf D.N) a) :
    ∃ t : D.T, (A : G) = (a : G) * (t : G) := by
  have ht : a⁻¹ * A ∈ D.B.subgroupOf D.N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (D.B.subgroupOf D.N) (a⁻¹ * A) = 1
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  refine ⟨⟨(a⁻¹ * A : D.N), ⟨ht, (a⁻¹ * A).property⟩⟩, ?_⟩
  change (A : G) = (a : G) * ((a : G)⁻¹ * (A : G))
  exact (mul_inv_cancel_left _ _).symm

theorem standardInflated_levi (hgeo : StandardLeviSplits C)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) (l : C.levi J) :
    standardInflated C hgeo J hJ rho (Subgroup.inclusion
      (show C.levi J ≤ C.parabolic b J from le_sup_left) l) = rho l := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact inflate_levi (C.parabolic b J) (C.levi J) (C.radical b J)
    (show C.levi J ≤ C.parabolic b J from le_sup_left)
    (show C.radical b J ≤ C.parabolic b J from le_sup_right)
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho l

theorem comp_iff_of_quotient_eq {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
    (L J : Finset I) (hL : L ⊆ b.support) (hJ : J ⊆ b.support)
    (v : D.W) (hv : C.imageSimple v L = J) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi L) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo L hL rho) (A a : D.N)
    (heq : QuotientGroup.mk' (D.B.subgroupOf D.N) A =
      QuotientGroup.mk' (D.B.subgroupOf D.N) a)
    (U : Subgroup G) (s t r : ℚ) :
    (rationalTheta (K := ℂ) U (A : G) s
        (rationalTheta (K := ℂ) (C.radical b J) (m : G) t f.val) =
      rationalTheta (K := ℂ) U ((A : G) * (m : G)) r f.val) ↔
    (rationalTheta (K := ℂ) U (a : G) s
        (rationalTheta (K := ℂ) (C.radical b J) (m : G) t f.val) =
      rationalTheta (K := ℂ) U ((a : G) * (m : G)) r f.val) := by
  obtain ⟨t0, ht0⟩ := exists_torus_factor_between (D := D) A a heq
  let hinv := inverse_levi_mem C hBN hroot L J v hv m hm
  let rhoJ := transportedRho C L J (m : G) hinv rho
  let g : standardInducedSpace C hgeo J hJ rhoJ :=
    ⟨rationalTheta (K := ℂ) (C.radical b J) (m : G) t f.val, by
      change ((t : ℂ) • theta (K := ℂ) (C.radical b J) (m : G) f.val) ∈
        standardInducedSpace C hgeo J hJ rhoJ
      exact (standardInducedSpace C hgeo J hJ rhoJ).smul_mem _
        (full_theta_mem_lift C hBN hroot hgeo L J hL hJ v hv m hm rho f)⟩
  let lJ : C.levi J := Subgroup.inclusion (torus_le_levi C J) t0
  let lL : C.levi L := conjugateLeviMap C L J (m : G) hinv lJ
  let q : C.parabolic b J := Subgroup.inclusion le_sup_left lJ
  let p0 : C.parabolic b L := Subgroup.inclusion le_sup_left lL
  have hconj : (q : G) * (m : G) = (m : G) * (p0 : G) := by
    change (t0 : G) * (m : G) =
      (m : G) * ((m : G)⁻¹ * (t0 : G) * ((m : G)⁻¹)⁻¹)
    group
  have hvalue : standardInflated C hgeo J hJ rhoJ q⁻¹ =
      standardInflated C hgeo L hL rho p0⁻¹ := by
    calc
      _ = rhoJ lJ⁻¹ := standardInflated_levi C hgeo J hJ rhoJ lJ⁻¹
      _ = rho lL⁻¹ := by
        change rho (conjugateLeviMap C L J (m : G) hinv lJ⁻¹) = rho lL⁻¹
        rw [map_inv]
      _ = _ := (standardInflated_levi C hgeo L hL rho lL⁻¹).symm
  have h := CoinducedRepresentativeReplacementR16.comp_iff_right_source
    (C.parabolic b L) (C.parabolic b J) U
    (standardInflated C hgeo L hL rho) (standardInflated C hgeo J hJ rhoJ)
    f g (a : G) (m : G) p0 q hconj hvalue s r
  rw [ht0]
  exact h

end Feit.CarterRepresentativeReplacementR16
