import Feit.CarterOriginalAveragesR15
import Feit.CarterMovingRankOneR15
import Feit.CarterCoefficientIntertwinerR15

/-! The actual full and reduced averages land in the next ORIGINAL-base
standard induced space, with the source representation transported on SAME V.
Only original-base Levi splits are used. No all-base geometry or landing
equation is assumed. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CarterOriginalMovingThetaR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingLeviEquivR15 CarterMovingRankOneR15
open RadicalAverageTranslationR14 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C)
  (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
  (w : D.W) (hw : C.imageSimple w J = K) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem leviEquiv_symm_val (l : C.levi K) :
    ((leviEquiv C hBN hroot w J K hw).symm l : G) =
      (C.representative w)⁻¹ * (l : G) * C.representative w := rfl

include hK in
theorem full_theta_levi (f : standardInducedSpace C hgeo J hJ rho)
    (l : C.levi K) (x : G) :
    theta (K := ℂ) (C.radical b K) (C.representative w) f.val ((l : G) * x) =
      movedRho C hBN hroot w J K hw rho l
        (theta (K := ℂ) (C.radical b K) (C.representative w) f.val x) := by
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
        ((C.representative w)⁻¹ * (e u : G) * ((l : G) * x)) :=
      (Equiv.sum_comp e (fun u : C.radical b K => f.val
        ((C.representative w)⁻¹ * (u : G) * ((l : G) * x)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [he]
      have hx : (C.representative w)⁻¹ * ((l : G) * (u : G) * (l : G)⁻¹) *
          ((l : G) * x) = ((leviEquiv C hBN hroot w J K hw).symm l : G) *
            ((C.representative w)⁻¹ * (u : G) * x) := by
        rw [leviEquiv_symm_val]
        group
      rw [hx]
      have hf := f.property (Subgroup.inclusion (show C.levi J ≤ C.parabolic b J
          from le_sup_left) ((leviEquiv C hBN hroot w J K hw).symm l))
        ((C.representative w)⁻¹ * (u : G) * x)
      change f.val (((leviEquiv C hBN hroot w J K hw).symm l : G) *
          ((C.representative w)⁻¹ * (u : G) * x)) =
        inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
          rho (Subgroup.inclusion le_sup_left ((leviEquiv C hBN hroot w J K hw).symm l))
          (f.val ((C.representative w)⁻¹ * (u : G) * x)) at hf
      have hl := inflate_levi (C.parabolic b J) (C.levi J) (C.radical b J)
        (show C.levi J ≤ C.parabolic b J from le_sup_left)
        (show C.radical b J ≤ C.parabolic b J from le_sup_right)
        (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
        ((leviEquiv C hBN hroot w J K hw).symm l)
      exact hf.trans (congrArg (fun T : Module.End ℂ (Fin d → ℂ) =>
        T (f.val ((C.representative w)⁻¹ * (u : G) * x))) hl)

theorem full_theta_mem (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.radical b K) (C.representative w) f.val ∈
      standardInducedSpace C hgeo K hK (movedRho C hBN hroot w J K hw rho) := by
  letI : ((C.radical b K).subgroupOf (C.parabolic b K)).Normal :=
    (hgeo.full K hK).normal
  intro a x
  obtain ⟨l, u, ha⟩ := (hgeo.full K hK).product a
  have hvalue : standardInflated C hgeo K hK (movedRho C hBN hroot w J K hw rho) a =
      movedRho C hBN hroot w J K hw rho l :=
    congrArg (movedRho C hBN hroot w J K hw rho)
      (projection_of_factor (C.parabolic b K) (C.levi K) (C.radical b K)
        (show C.levi K ≤ C.parabolic b K from le_sup_left)
        (show C.radical b K ≤ C.parabolic b K from le_sup_right)
        (hgeo.full K hK).disjoint (hgeo.full K hK).product a l u ha)
  change theta (K := ℂ) (C.radical b K) (C.representative w) f.val ((a : G) * x) =
    standardInflated C hgeo K hK (movedRho C hBN hroot w J K hw rho) a
      (theta (K := ℂ) (C.radical b K) (C.representative w) f.val x)
  rw [ha, mul_assoc, full_theta_levi C hBN hroot hgeo J K hJ hK w hw rho,
    CarterCoefficientIntertwinerR15.theta_radical_invariant, hvalue]

theorem reduced_theta_mem (hG1 : FullToReducedGeometry C)
    (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.reducedU K w) (C.representative w) f.val ∈
      standardInducedSpace C hgeo K hK (movedRho C hBN hroot w J K hw rho) := by
  rw [← CarterOriginalAveragesR15.full_to_reduced C hG1 hgeo J K hJ hK w hw rho f]
  exact full_theta_mem C hBN hroot hgeo J K hJ hK w hw rho f

def fullThetaMap :
    Representation.IntertwiningMap
      (Representation.coind (C.parabolic b J).subtype (standardInflated C hgeo J hJ rho))
      (Representation.coind (C.parabolic b K).subtype
        (standardInflated C hgeo K hK (movedRho C hBN hroot w J K hw rho))) where
  toLinearMap := ((theta (K := ℂ) (C.radical b K) (C.representative w)).comp
    (standardInducedSpace C hgeo J hJ rho).subtype).codRestrict _
      (full_theta_mem C hBN hroot hgeo J K hJ hK w hw rho)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (Nat.card (C.radical b K) : ℂ)⁻¹ • (∑ u : C.radical b K,
      f.val (((C.representative w)⁻¹ * ((u : G)⁻¹ * x)) * g)) =
      (Nat.card (C.radical b K) : ℂ)⁻¹ • ∑ u : C.radical b K,
        f.val ((C.representative w)⁻¹ * ((u : G)⁻¹ * (x * g)))
    simp only [mul_assoc]

theorem fullThetaMap_apply (f : standardInducedSpace C hgeo J hJ rho) (x : G) :
    (fullThetaMap C hBN hroot hgeo J K hJ hK w hw rho f).val x =
      theta (K := ℂ) (C.radical b K) (C.representative w) f.val x := rfl

end Feit.CarterOriginalMovingThetaR15
