import Feit.CarterOriginalBaseFactProposalsR14

/-! WORK proof: convert the original U*L factorization to L*U by inverses.
No old source fact is supplied. The fixed-base facts remain explicit hypotheses.
Parent205 and its root-cardinality parent have not yet passed elaboration. -/
noncomputable section

namespace Feit.CarterOriginalBaseLeviSplitsR14
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G : Type*} [Group G]

theorem leviSplit_of_reverse_product {L U : Subgroup G}
    (hn : (U.subgroupOf (L ⊔ U)).Normal)
    (hd : U ⊓ L = ⊥)
    (hp : ∀ x : ↥(L ⊔ U), ∃ u : U, ∃ l : L,
      (x : G) = (u : G) * (l : G)) : LeviSplit L U := by
  refine ⟨hn, (inf_comm L U).trans hd, ?_⟩
  intro x
  rcases hp x⁻¹ with ⟨u, l, hul⟩
  refine ⟨l⁻¹, u⁻¹, ?_⟩
  have h := congrArg (fun g : G => g⁻¹) hul
  simpa only [Subgroup.coe_inv, inv_inv, mul_inv_rev] using h

variable {I X Y : Type*} [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} {C : RootCoordinates P b D}

/-- All projection-ready splits are derived from the same original-base facts.
The local inclusion follows from the actual parabolic intersection equality. -/
theorem standardLeviSplits (h : StandardLeviFacts C) : StandardLeviSplits C := by
  constructor
  · intro J hJ
    exact leviSplit_of_reverse_product (h.full_normal J hJ)
      (h.full_disjoint J hJ) (h.full_product J hJ)
  · intro J K hJK hK
    exact leviSplit_of_reverse_product (h.local_normal J K hJK hK)
      (h.local_disjoint J K hJK hK) (h.local_product J K hJK hK)
  · intro J K hJK hK
    rw [h.local_intersection J K hJK hK]
    exact inf_le_right

end Feit.CarterOriginalBaseLeviSplitsR14
