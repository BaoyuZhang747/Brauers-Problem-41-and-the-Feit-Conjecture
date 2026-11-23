import Feit.CarterPositiveLeviUR15

/-! The original positive Levi subgroup is the literal intersection of the
original U with its Levi. The existing split and root partition are reused. -/
noncomputable section
namespace Feit.CarterPositiveLeviIntersectionR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15

variable {G : Type*} [Group G]

theorem split_sup_inf_eq {L R V : Subgroup G}
    (h : LeviSplit L R) (hVL : V ≤ L) : (V ⊔ R) ⊓ L = V := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v, r, he⟩ := (restrict_left_split h hVL).product ⟨x, hx.1⟩
    change x = (v : G) * (r : G) at he
    have hrL : (r : G) ∈ L := by
      have hm := L.mul_mem (L.inv_mem (hVL v.property)) hx.2
      have hvx : (v : G)⁻¹ * x = (r : G) := by
        rw [he]
        exact inv_mul_cancel_left (v : G) (r : G)
      rwa [hvx] at hm
    have hr1 : (r : G) = 1 := by
      have hh : (r : G) ∈ (⊥ : Subgroup G) := by
        rw [← h.disjoint]
        exact ⟨hrL, r.property⟩
      exact Subgroup.mem_bot.mp hh
    rw [he, hr1, mul_one]
    exact v.property
  · exact le_inf le_sup_left hVL

variable {I X Y : Type*} [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem positiveLeviU_eq_U_inf_levi {p : ℕ} (hBN : SplitBNAxioms C p)
    (hproduct : ReducedWordProduct C) (hgeo : StandardLeviSplits C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    positiveLeviU C J = D.U ⊓ C.levi J := by
  rw [← positiveLeviU_sup_radical C hBN hproduct J]
  exact (split_sup_inf_eq (hgeo.full J hJ) (positiveLeviU_le_levi C J)).symm

end Feit.CarterPositiveLeviIntersectionR15
