import Feit.CoprimeMultiplicitySourceGeometryR2

/-! The source's original proper parabolic contains the actual intersection.
Thus the proper-intersection clause of the final matched-pair construction
is derived from the original hypotheses, without a new geometry premise. -/

namespace Feit.OriginalParabolicIntersectionR13

variable {A : Type*} [Group A]

/-- A proper subgroup of the original N containing the original Levi forces
N intersect H to be a proper subgroup of N. No finiteness is needed. -/
theorem intersection_lt_of_le_proper
    (N H : Subgroup A) (P : Subgroup N)
    (hLP : H.subgroupOf N ≤ P) (hP : P < ⊤) : N ⊓ H < N := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  have htop : (⊤ : Subgroup N) ≤ P := by
    intro n _
    have hm : (n : A) ∈ N ⊓ H := by
      rw [heq]
      exact n.property
    exact hLP hm.2
  exact (not_le_of_gt hP) htop

end Feit.OriginalParabolicIntersectionR13
