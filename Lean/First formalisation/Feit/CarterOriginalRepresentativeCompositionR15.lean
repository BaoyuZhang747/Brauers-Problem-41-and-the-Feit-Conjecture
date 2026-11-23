import Feit.CarterOriginalAveragesR15
import Feit.CarterRepresentativeDefectR15

/-! The literal chosen-representative defect in additive Carter composition.
The defect belongs to the original torus and its original rho matrix is
derived from inflation. No multiplicative section is assumed. -/
noncomputable section
namespace Feit.CarterOriginalRepresentativeCompositionR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRepresentativeDefectR15 RadicalAverageTranslationR14
open ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_product_torus_factor (w v : D.W) :
    ∃ t : D.T, C.representative w * C.representative v =
      C.representative (w * v) * (t : G) := by
  have hq : QuotientGroup.mk' (D.B.subgroupOf D.N) (C.lift w * C.lift v) = w * v := by
    rw [map_mul, C.lift_quotient, C.lift_quotient]
  simpa only [RootCoordinates.representative, Subgroup.coe_mul] using
    exists_torus_factor C (C.lift w * C.lift v) (w * v) hq

theorem original_theta_right_torus (hgeo : StandardLeviSplits C)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (U : Subgroup G) (n : G) (t : D.T)
    (f : standardInducedSpace C hgeo J hJ rho) (x : G) :
    theta (K := ℂ) U (n * (t : G)) f.val x =
      rho (Subgroup.inclusion (torus_le_levi C J) t⁻¹)
        (theta (K := ℂ) U n f.val x) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  have h := CarterRepresentativeChangeR14.theta_right_source
    (C.parabolic b J) (standardInflated C hgeo J hJ rho) U n
    (Subgroup.inclusion (torus_le_parabolic C J) t) f x
  change theta (K := ℂ) U (n * (t : G)) f.val x =
    inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      rho (Subgroup.inclusion le_sup_left (Subgroup.inclusion (torus_le_levi C J) t⁻¹))
      (theta (K := ℂ) U n f.val x) at h
  have hl := inflate_levi (C.parabolic b J) (C.levi J) (C.radical b J)
    (show C.levi J ≤ C.parabolic b J from le_sup_left)
    (show C.radical b J ≤ C.parabolic b J from le_sup_right)
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
    (Subgroup.inclusion (torus_le_levi C J) t⁻¹)
  exact h.trans (congrArg (fun T : Module.End ℂ (Fin d → ℂ) =>
    T (theta (K := ℂ) U n f.val x)) hl)

theorem reduced_comp_chosen (hG2 : AdditiveRootProduct C)
    (hgeo : StandardLeviSplits C) (J K M : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (hM : M ⊆ b.support)
    (w v : D.W) (hv : C.imageSimple v J = K) (hw : C.imageSimple w K = M)
    (hlen : C.coxeter.length (w * v) = C.coxeter.length w + C.coxeter.length v)
    {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    ∃ t : D.T, C.representative w * C.representative v =
        C.representative (w * v) * (t : G) ∧
      ∀ (f : standardInducedSpace C hgeo J hJ rho) (x : G),
        theta (K := ℂ) (C.reducedU M w) (C.representative w)
          (theta (K := ℂ) (C.reducedU K v) (C.representative v) f.val) x =
        rho (Subgroup.inclusion (torus_le_levi C J) t⁻¹)
          (theta (K := ℂ) (C.reducedU M (w * v)) (C.representative (w * v)) f.val x) := by
  obtain ⟨t, ht⟩ := exists_product_torus_factor C w v
  refine ⟨t, ht, ?_⟩
  intro f x
  have he := congrArg (fun F : Module.End ℂ (G → Fin d → ℂ) => F f.val x)
    (CarterOriginalAveragesR15.reduced_comp (k := ℂ) (V := Fin d → ℂ)
      C hG2 J K M hJ hK hM w v hv hw hlen)
  change theta (K := ℂ) (C.reducedU M w) (C.representative w)
      (theta (K := ℂ) (C.reducedU K v) (C.representative v) f.val) x =
    theta (K := ℂ) (C.reducedU M (w * v))
      (C.representative w * C.representative v) f.val x at he
  rw [he, ht]
  exact original_theta_right_torus C hgeo J hJ rho _ _ t f x

end Feit.CarterOriginalRepresentativeCompositionR15
