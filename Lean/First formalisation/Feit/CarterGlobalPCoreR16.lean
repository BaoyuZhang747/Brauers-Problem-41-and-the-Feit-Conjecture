import Feit.CarterUnipotentNormalizerR16
import Feit.CarterBorelProjectionR15
import Mathlib.GroupTheory.Nilpotent

/-! Global p-core freeness from the original U normalizer and split Borel.
This does not assert the missing local BN realization for a general Levi. -/
noncomputable section
namespace Feit.CarterGlobalPCoreR16

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

theorem maximal_p_subgroup_of_normalizer (hp : p.Prime) (U B : Subgroup G)
    (hN : Subgroup.normalizer U = B)
    (hB : ∀ H : Subgroup G, IsPGroup p H → H ≤ B → H ≤ U)
    (S : Subgroup G) (hS : IsPGroup p S) (hUS : U ≤ S) : S = U := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Group.IsNilpotent S := hS.isNilpotent
  let K : Subgroup S := U.subgroupOf S
  let N : Subgroup G := (Subgroup.normalizer K).map S.subtype
  have hpN : IsPGroup p N := (hS.to_subgroup (Subgroup.normalizer K)).map S.subtype
  have hNB : N ≤ B := by
    rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈ (Subgroup.normalizer U).subgroupOf S := by
      rw [Subgroup.subgroupOf_normalizer_eq hUS]
      exact hy
    change (y : G) ∈ Subgroup.normalizer U at hy'
    change (y : G) ∈ B
    simpa only [hN] using hy'
  have hNU : N ≤ U := hB N hpN hNB
  have he : Subgroup.normalizer K = K := by
    apply le_antisymm _ Subgroup.le_normalizer
    intro y hy
    exact hNU (show (y : G) ∈ N from ⟨y, hy, rfl⟩)
  have htop : K = ⊤ :=
    normalizerCondition_iff_only_full_group_self_normalizing.mp
      (Group.normalizerCondition_of_isNilpotent (G := S)) K he
  exact le_antisymm (Subgroup.subgroupOf_eq_top.mp htop) hUS

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {I X Y : Type*} [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hBN : SplitBNAxioms C p)

include pin hproduct hBN in
theorem U_maximal_p (S : Subgroup G) (hS : IsPGroup p S) (hUS : D.U ≤ S) :
    S = D.U :=
  maximal_p_subgroup_of_normalizer hBN.prime D.U D.B
    (CarterUnipotentNormalizerR16.normalizer_U_eq_B C pin hproduct hBN)
    (CarterBorelProjectionR15.p_subgroup_le_B_le_U C hBN) S hS hUS

def unipotentSylow : Sylow p G :=
  { toSubgroup := D.U
    isPGroup' := hBN.U_pgroup
    is_maximal' := fun hS hUS => U_maximal_p C pin hproduct hBN _ hS hUS }

include pin hproduct hBN in
theorem normal_p_subgroup_eq_bot (H : Subgroup G) (hH : H.Normal)
    (hpH : IsPGroup p H) : H = ⊥ := by
  letI : H.Normal := hH
  have hs : IsPGroup p (D.U ⊔ H : Subgroup G) :=
    hBN.U_pgroup.to_sup_of_normal_right hpH
  have he : D.U ⊔ H = D.U :=
    U_maximal_p C pin hproduct hBN _ hs le_sup_left
  have hHU : H ≤ D.U := by
    rw [← he]
    exact le_sup_right
  exact CarterTorusPCoreR15.normal_p_subgroup_le_B_eq_bot C hBN H hH hpH
    (hHU.trans hBN.U_le_B)

end Feit.CarterGlobalPCoreR16
