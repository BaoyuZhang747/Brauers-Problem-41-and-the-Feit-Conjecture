import Feit.CarterTorusPCoreR15
import Feit.CarterSupportProjectionR15

/-! The actual original Borel projection and containment of its p-subgroups.
No Sylow or general Levi p-core assertion is a premise. -/
noncomputable section
namespace Feit.CarterBorelProjectionR15
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem torus_first_factor (x : D.B) :
    ∃ t : D.T, ∃ u : D.U, (x : G) = (t : G) * u := by
  obtain ⟨u, t, h⟩ := hBN.split_product x⁻¹
  refine ⟨t⁻¹, u⁻¹, ?_⟩
  have hv : (x : G)⁻¹ = (u : G) * t := h
  simpa only [inv_inv, mul_inv_rev, Subgroup.coe_inv] using congrArg Inv.inv hv

def borelProjection : D.B →* D.T := by
  letI : (D.U.subgroupOf D.B).Normal := hBN.U_normal
  exact ParabolicLeviProjectionR13.projection D.B D.T D.U
    inf_le_left hBN.U_le_B (by rw [inf_comm]; exact hBN.split_disjoint)
    (torus_first_factor C hBN)

theorem borelProjection_eq_one_iff (x : D.B) :
    borelProjection C hBN x = 1 ↔ (x : G) ∈ D.U := by
  letI : (D.U.subgroupOf D.B).Normal := hBN.U_normal
  exact CarterSupportProjectionR15.projection_eq_one_iff D.B D.T D.U
    inf_le_left hBN.U_le_B (by rw [inf_comm]; exact hBN.split_disjoint)
    (torus_first_factor C hBN) x

include hBN in
theorem p_subgroup_le_B_le_U (H : Subgroup G) (hH : IsPGroup p H)
    (hHB : H ≤ D.B) : H ≤ D.U := by
  let A : Subgroup D.T := (H.subgroupOf D.B).map (borelProjection C hBN)
  have hpA : IsPGroup p A :=
    (hH.comap_subtype (K := D.B)).map (borelProjection C hBN)
  have hm : A.map D.T.subtype = ⊥ := by
    apply CarterTorusPCoreR15.p_subgroup_le_torus_eq_bot C hBN _
      (hpA.map D.T.subtype)
    rintro y ⟨t, ht, rfl⟩
    exact t.property
  have hA : A = ⊥ := (A.map_eq_bot_iff_of_injective Subtype.val_injective).mp hm
  intro x hx
  let y : D.B := ⟨x, hHB hx⟩
  have hy : borelProjection C hBN y ∈ A := ⟨y, hx, rfl⟩
  rw [hA] at hy
  exact (borelProjection_eq_one_iff C hBN y).mp (Subgroup.mem_bot.mp hy)

end Feit.CarterBorelProjectionR15
