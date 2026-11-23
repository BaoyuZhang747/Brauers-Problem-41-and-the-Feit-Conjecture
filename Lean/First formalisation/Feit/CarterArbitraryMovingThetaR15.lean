import Feit.CarterLiftReductionR15
import Feit.CarterOriginalMovingThetaR15

/-! Actual moving landing for arbitrary normalizer lifts on the SAME original
coefficient space. The inverse Levi membership is derived from the quotient
and actual root conjugation; the resulting source is literal transportedRho.
No chosen-section source representation is substituted for an arbitrary lift. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CarterArbitraryMovingThetaR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRootGroupsR15 CarterLiftAveragesR15
open RadicalAverageTranslationR14 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

section GenericLanding
variable (hgeo : StandardLeviSplits C)
  (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
  (n : G) (h : ∀ l : C.levi K, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
  {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hK in
theorem full_theta_levi (f : standardInducedSpace C hgeo J hJ rho)
    (l : C.levi K) (x : G) :
    theta (K := ℂ) (C.radical b K) n f.val ((l : G) * x) =
      transportedRho C J K n h rho l
        (theta (K := ℂ) (C.radical b K) n f.val x) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  letI : ((C.radical b K).subgroupOf (C.parabolic b K)).Normal :=
    (hgeo.full K hK).normal
  let hnorm : C.levi K ≤ Subgroup.normalizer (C.radical b K : Set G) :=
    (show C.levi K ≤ C.parabolic b K from le_sup_left).trans
      (Subgroup.le_normalizer_of_normal_subgroupOf
        (show C.radical b K ≤ C.parabolic b K from le_sup_right))
  let e : C.radical b K ≃ C.radical b K :=
    ((C.radical b K).normalizerMonoidHom ⟨(l : G), hnorm l.property⟩).toEquiv
  have he (u : C.radical b K) : (e u : G) = (l : G) * (u : G) * (l : G)⁻¹ := rfl
  rw [theta_apply, theta_apply, map_smul, map_sum]
  apply congrArg (fun v : Fin d → ℂ => (Nat.card (C.radical b K) : ℂ)⁻¹ • v)
  calc
    _ = ∑ u : C.radical b K, f.val
        (n⁻¹ * (e u : G) * ((l : G) * x)) :=
      (Equiv.sum_comp e (fun u : C.radical b K => f.val
        (n⁻¹ * (u : G) * ((l : G) * x)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [he]
      have hx : n⁻¹ * ((l : G) * (u : G) * (l : G)⁻¹) *
          ((l : G) * x) = (conjugateLeviMap C J K n h l : G) *
            (n⁻¹ * (u : G) * x) := by
        change n⁻¹ * ((l : G) * (u : G) * (l : G)⁻¹) * ((l : G) * x) =
          (n⁻¹ * (l : G) * (n⁻¹)⁻¹) * (n⁻¹ * (u : G) * x)
        group
      rw [hx]
      have hf := f.property (Subgroup.inclusion (show C.levi J ≤ C.parabolic b J
          from le_sup_left) (conjugateLeviMap C J K n h l))
        (n⁻¹ * (u : G) * x)
      change f.val ((conjugateLeviMap C J K n h l : G) *
          (n⁻¹ * (u : G) * x)) =
        inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
          rho (Subgroup.inclusion le_sup_left (conjugateLeviMap C J K n h l))
          (f.val (n⁻¹ * (u : G) * x)) at hf
      have hl := inflate_levi (C.parabolic b J) (C.levi J) (C.radical b J)
        (show C.levi J ≤ C.parabolic b J from le_sup_left)
        (show C.radical b J ≤ C.parabolic b J from le_sup_right)
        (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
        (conjugateLeviMap C J K n h l)
      exact hf.trans (congrArg (fun T : Module.End ℂ (Fin d → ℂ) =>
        T (f.val (n⁻¹ * (u : G) * x))) hl)

theorem full_theta_mem (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.radical b K) n f.val ∈
      standardInducedSpace C hgeo K hK (transportedRho C J K n h rho) := by
  letI : ((C.radical b K).subgroupOf (C.parabolic b K)).Normal :=
    (hgeo.full K hK).normal
  intro a x
  obtain ⟨l, u, ha⟩ := (hgeo.full K hK).product a
  have hvalue : standardInflated C hgeo K hK (transportedRho C J K n h rho) a =
      transportedRho C J K n h rho l :=
    congrArg (transportedRho C J K n h rho)
      (projection_of_factor (C.parabolic b K) (C.levi K) (C.radical b K)
        (show C.levi K ≤ C.parabolic b K from le_sup_left)
        (show C.radical b K ≤ C.parabolic b K from le_sup_right)
        (hgeo.full K hK).disjoint (hgeo.full K hK).product a l u ha)
  change theta (K := ℂ) (C.radical b K) n f.val ((a : G) * x) =
    standardInflated C hgeo K hK (transportedRho C J K n h rho) a
      (theta (K := ℂ) (C.radical b K) n f.val x)
  rw [ha, mul_assoc, full_theta_levi C hgeo J K hJ hK n h rho,
    CarterCoefficientIntertwinerR15.theta_radical_invariant, hvalue]

end GenericLanding

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem levi_conjugate_lift (J K : Finset I) (w : D.W)
    (hw : C.imageSimple w J = K) (a : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) :
    C.conjugate (a : G) (C.levi J) = C.levi K := by
  rw [conjugate_lift C (C.levi J)
    ((CarterRepresentativeDefectR15.torus_le_levi C J).trans (C.levi J).le_normalizer)
    a w ha, levi_conjugate C hBN hroot, hw]

include hBN hroot in
theorem inverse_levi_mem (J K : Finset I) (w : D.W)
    (hw : C.imageSimple w J = K) (a : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) (l : C.levi K) :
    (MulAut.conj (a : G)⁻¹) (l : G) ∈ C.levi J := by
  have he := levi_conjugate_lift C hBN hroot J K w hw a ha
  have hcancel : (MulAut.conj (a : G)).toMonoidHom
      ((MulAut.conj (a : G)⁻¹) (l : G)) = (l : G) := by
    change (a : G) * ((a : G)⁻¹ * (l : G) * ((a : G)⁻¹)⁻¹) * (a : G)⁻¹ = (l : G)
    group
  have hback : C.levi K ≤ C.conjugate (a : G) (C.levi J) := le_of_eq he.symm
  have hx : (MulAut.conj (a : G)).toMonoidHom
      ((MulAut.conj (a : G)⁻¹) (l : G)) ∈ C.conjugate (a : G) (C.levi J) := by
    apply hback
    rw [hcancel]
    exact l.property
  exact (Subgroup.mem_map_iff_mem
    (f := (MulAut.conj (a : G)).toMonoidHom) (K := C.levi J)
    (x := (MulAut.conj (a : G)⁻¹) (l : G))
    (MulAut.conj (a : G)).injective).mp hx

theorem full_theta_mem_lift (hgeo : StandardLeviSplits C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K) (a : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.radical b K) (a : G) f.val ∈
      standardInducedSpace C hgeo K hK
        (transportedRho C J K (a : G) (inverse_levi_mem C hBN hroot J K w hw a ha) rho) :=
  full_theta_mem C hgeo J K hJ hK (a : G)
    (inverse_levi_mem C hBN hroot J K w hw a ha) rho f

theorem reduced_theta_mem_lift (hgeo : StandardLeviSplits C)
    (hG1 : FullToReducedGeometry C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K) (a : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.reducedU K w) (a : G) f.val ∈
      standardInducedSpace C hgeo K hK
        (transportedRho C J K (a : G) (inverse_levi_mem C hBN hroot J K w hw a ha) rho) := by
  rw [← CarterLiftReductionR15.full_to_reduced_lift C hBN hG1 hgeo
    J K hJ hK w hw a ha rho f]
  exact full_theta_mem_lift C hBN hroot hgeo J K hJ hK w hw a ha rho f

end Feit.CarterArbitraryMovingThetaR15
