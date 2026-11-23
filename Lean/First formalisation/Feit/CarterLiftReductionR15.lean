import Feit.CarterLiftAveragesR15

/-! Full-to-reduced averaging for every actual normalizer lift. The conjugated
discarded subgroup is independent of the lift by its derived torus
normalization, so the original G1 geometry applies to the literal product. -/
noncomputable section
namespace Feit.CarterLiftReductionR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterLiftAveragesR15 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem full_to_reduced_lift (hG1 : FullToReducedGeometry C)
    (hgeo : StandardLeviSplits C) (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (w : D.W)
    (hw : C.imageSimple w J = K) (a : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.radical b K) (a : G) f.val =
      theta (K := ℂ) (C.reducedU K w) (a : G) f.val := by
  obtain ⟨hdis, hA, hH, hprod, hconj⟩ := hG1 J K hJ hK w hw
  let A := C.radical b K ⊓ C.inversionU (C.longest * w⁻¹)
  have hnorm : D.T ≤ Subgroup.normalizer A :=
    (le_inf (torus_le_normalizer_radical C hBN b K)
      (torus_le_normalizer_inversionU C hBN (C.longest * w⁻¹))).trans
        Subgroup.inf_normalizer_le_normalizer_inf
  have he : C.conjugate (a : G)⁻¹ A =
      C.conjugate (C.representative w)⁻¹ A := by
    calc
      _ = C.conjugate (C.representative w⁻¹) A :=
        conjugate_lift C A hnorm a⁻¹ w⁻¹ (by rw [map_inv, ha])
      _ = _ := (conjugate_lift C A hnorm (C.lift w)⁻¹ w⁻¹
        (by rw [map_inv, C.lift_quotient])).symm
  have hc : C.conjugate (a : G)⁻¹ A ≤ C.radical b J := by
    rw [he]
    exact hconj
  exact RadicalThetaReductionR14.theta_reduction A (C.reducedU K w)
    (C.radical b K) (C.radical b J) (a : G) hA hH hdis hprod hc f.val
    (CarterOriginalAveragesR15.original_coind_left_invariant C hgeo J hJ rho f)

end Feit.CarterLiftReductionR15
