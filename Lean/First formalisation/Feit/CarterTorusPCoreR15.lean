import Feit.CarterSplitRootCarrierR14

/-! Consequences of the original p-prime torus and saturated BN core.
The general Levi p-core statement is not assumed or concluded. -/
noncomputable section
open scoped Classical
namespace Feit.CarterTorusPCoreR15
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem p_subgroup_le_torus_eq_bot (H : Subgroup G) (hH : IsPGroup p H)
    (hHT : H ≤ D.T) : H = ⊥ := by
  have hd : Disjoint H D.T :=
    IsPGroup.disjoint_of_coprime hH IsPGroup.card hBN.torus_pprime
  apply (Subgroup.eq_bot_iff_forall H).mpr
  intro x hx
  exact Subgroup.disjoint_def.mp hd hx (hHT hx)

include hBN in
theorem normal_subgroup_le_torus (H : Subgroup G) (hH : H.Normal)
    (hHB : H ≤ D.B) : H ≤ D.T := by
  rw [← hBN.core]
  refine le_iInf fun n => ?_
  intro x hx
  change x ∈ D.B.map (MulAut.conj (n : G)).toMonoidHom
  refine ⟨(n : G)⁻¹ * x * n, hHB ?_, ?_⟩
  · simpa only [inv_inv] using hH.conj_mem x hx (n : G)⁻¹
  · simp [MulAut.conj_apply, mul_assoc]

include hBN in
theorem normal_p_subgroup_le_B_eq_bot (H : Subgroup G) (hH : H.Normal)
    (hpH : IsPGroup p H) (hHB : H ≤ D.B) : H = ⊥ :=
  p_subgroup_le_torus_eq_bot C hBN H hpH (normal_subgroup_le_torus C hBN H hH hHB)

theorem rootsIn_empty : C.rootsIn ∅ = ∅ := by
  ext a
  simp [RootCoordinates.rootsIn, RootCoordinates.rootSpan, P.ne_zero]

theorem levi_empty : C.levi ∅ = D.T := by
  simp [RootCoordinates.levi, rootsIn_empty C, RootCoordinates.generatedRoots]

include hBN in
theorem empty_levi_p_subgroup_eq_bot (H : Subgroup (C.levi ∅))
    (hH : IsPGroup p H) : H = ⊥ := by
  apply (H.map_eq_bot_iff_of_injective
    (f := (C.levi ∅).subtype) Subtype.val_injective).mp
  apply p_subgroup_le_torus_eq_bot C hBN _ (hH.map (C.levi ∅).subtype)
  rintro x ⟨y, hy, rfl⟩
  rw [← levi_empty C]
  exact y.property

end Feit.CarterTorusPCoreR15
