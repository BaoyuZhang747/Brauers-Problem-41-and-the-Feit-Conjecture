import Feit.ActualCentralDefectPublishedInputsR2

/-! Navarro (1998), Corollary 9.6, printed page 196 (PDF page 206):
each block of a normal subgroup of p-power index has a unique covering
block. The actual covering product and algebraically closed coefficient
scope are pinned in p-index-unique-covering-resume2-reference-review.json.

The universal statement is an explicit published input with no inhabitant.
The subsequent helper constructs the upper block and an actual maximal
nonzero Brauer-projection subgroup from it. Lower-block invariance remains
a separate prerequisite; it is not inferred from unique upper covering.
-/

noncomputable section
namespace Feit.ActualPIndexCoveringInputR2
open ModularBlocks ActualBlockCoveringR2 ActualBrauerProjectionR2
open ActualCentralDefectPublishedInputsR2
universe u

def UniqueCoveringInput (p : ℕ) (K : Type u) [Field K] [IsAlgClosed K]
    [CharP K p] [Fact p.Prime] : Prop :=
  ∀ (E : Type u) [Group E] [Finite E] (N : Subgroup E) [N.Normal],
    IsPGroup p (E ⧸ N) → ∀ b : Block K N, ∃! B : Block K E, Covers N B b

variable {p : ℕ} {K E : Type u} [Field K] [IsAlgClosed K]
  [CharP K p] [Fact p.Prime] [Group E] [Finite E]
  (N : Subgroup E) [N.Normal] (Z : Subgroup E) (b : Block K N)

/-- The upper block and defect subgroup are obtained from general covering
and finite maximality, rather than supplied as source conclusions. -/
theorem exists_hypothesis51 (hcover : UniqueCoveringInput p K)
    (hZN : Z ≤ N) (hcentral : Z ≤ Subgroup.center E) (hindex : IsPGroup p (E ⧸ N))
    (hinv : ∀ g : E, mapBlock (conjugationAction N g) b = b)
    (hdefect : IsDefectGroupByProjection p b (Z.subgroupOf N)) :
    ∃ (B : Block K E) (D : Subgroup E), Hypothesis51 p N Z b B D := by
  obtain ⟨B, hB, hunique⟩ := hcover E N hindex b
  obtain ⟨D, hD⟩ := exists_defect_group_by_projection p B
  exact ⟨B, D, hZN, hcentral, hindex, hinv, hdefect, hB, hunique, hD⟩

end Feit.ActualPIndexCoveringInputR2
