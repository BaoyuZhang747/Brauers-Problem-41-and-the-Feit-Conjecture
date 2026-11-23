import Feit.CarterRepresentativeDefectR15

/-! Actual normalizer lifts of the same Weyl element have the same double
coset modulo a subgroup containing the original torus. In particular the
literal n*m*n inverse and the chosen representative of u*v*u inverse label
the same original parabolic support cell. No multiplicative section is used. -/
noncomputable section
namespace Feit.CarterConjugateSupportCellR16
open CarterSplitRootCarrierR14 CarterRepresentativeDefectR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem double_coset_lift_iff (H : Subgroup G) (hT : D.T ≤ H)
    (a : D.N) (w : D.W)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) (x : G) :
    (∃ p : H, ∃ q : H, x = (p : G) * (a : G) * (q : G)) ↔
      ∃ p : H, ∃ q : H, x = (p : G) * C.representative w * (q : G) := by
  obtain ⟨t, ht⟩ := exists_torus_factor C a w ha
  constructor
  · rintro ⟨p, q, hx⟩
    refine ⟨p, ⟨(t : G) * (q : G), H.mul_mem (hT t.property) q.property⟩, ?_⟩
    change x = (p : G) * C.representative w * ((t : G) * (q : G))
    rw [hx, ht]
    simp only [mul_assoc]
  · rintro ⟨p, q, hx⟩
    refine ⟨p, ⟨(t : G)⁻¹ * (q : G), H.mul_mem (H.inv_mem (hT t.property)) q.property⟩, ?_⟩
    change x = (p : G) * (a : G) * ((t : G)⁻¹ * (q : G))
    rw [hx, ht]
    simp only [mul_assoc, mul_inv_cancel_left]

theorem double_coset_conjugate_iff (J : Finset I) (u v : D.W) (x : G) :
    (∃ p : C.parabolic b J, ∃ q : C.parabolic b J,
      x = (p : G) *
        (C.representative u * C.representative v * (C.representative u)⁻¹) * (q : G)) ↔
      ∃ p : C.parabolic b J, ∃ q : C.parabolic b J,
        x = (p : G) * C.representative (u * v * u⁻¹) * (q : G) := by
  have hq : QuotientGroup.mk' (D.B.subgroupOf D.N)
      (C.lift u * C.lift v * (C.lift u)⁻¹) = u * v * u⁻¹ := by
    rw [map_mul, map_mul, map_inv, C.lift_quotient, C.lift_quotient]
  exact double_coset_lift_iff C (C.parabolic b J) (torus_le_parabolic C J)
    (C.lift u * C.lift v * (C.lift u)⁻¹) (u * v * u⁻¹) hq x

end Feit.CarterConjugateSupportCellR16
