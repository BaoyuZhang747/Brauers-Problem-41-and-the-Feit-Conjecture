import Feit.MarkedLinearRadicalFixedSpacesR6
import Feit.WeightedUnipotentPGroupR2

/-! Derive p-group structure for the actual flag radical from its literal
strict block support.  The generic positive-weight subgroup is identified
by proving equality of matrix conditions, not by renaming a centralizer. -/

noncomputable section
namespace Feit.MarkedLinearRadicalPGroupR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open MarkedLinearRadicalFixedSpacesR6 WeightedUnipotentSubgroupsR2 WeightedMatrixFiltrationR2

variable (K : Type*) [Field K] (l v : ℕ)

def flagWeight : Index l v → ℤ := fun i => -(block l v i : ℤ)

theorem radical_eq_weightSubgroup :
    unipotentRadical K l v = unitSubgroup K (flagWeight l v) 1 (by decide) := by
  ext g
  constructor
  · intro hg i j hij
    have hle : block l v j ≤ block l v i := by
      change -(block l v i : ℤ) - -(block l v j : ℤ) < 1 at hij
      omega
    change g.val i j - (1 : Matrix (Index l v) (Index l v) K) i j = 0
    rw [radical_entry K l v g hg i j hle, sub_self]
  · intro hg
    apply (mem_unipotentRadical_iff K l v g).mpr
    have he : ∀ i j, block l v j ≤ block l v i →
        g.val i j = (1 : Matrix (Index l v) (Index l v) K) i j := by
      intro i j hij
      have h := hg i j (by change -(block l v i : ℤ) - -(block l v j : ℤ) < 1; omega)
      exact sub_eq_zero.mp h
    constructor
    · intro i j hij
      rw [he i j (le_of_lt hij)]
      have hne : i ≠ j := by rintro rfl; exact (lt_irrefl _ hij)
      simp [hne]
    · ext i j
      change (if block l v i = block l v j then g.val i j else 0) =
        (1 : Matrix (Index l v) (Index l v) K) i j
      by_cases hij : block l v i = block l v j
      · simp [hij, he i j (le_of_eq hij.symm)]
      · have hne : i ≠ j := fun h => hij (congrArg (block l v) h)
        simp [hij, hne]

theorem radical_card : Nat.card (unipotentRadical K l v) =
    Nat.card K ^ Module.finrank K (filtration K (flagWeight l v) 1) := by
  rw [radical_eq_weightSubgroup]
  exact card_unitSubgroup K (flagWeight l v) 1 (by decide)

theorem radical_isPGroup [Finite K] (p : ℕ) [CharP K p] :
    IsPGroup p (unipotentRadical K l v) := by
  rw [radical_eq_weightSubgroup]
  exact isPGroup_unitSubgroup K p (flagWeight l v) 1 (by decide)

end Feit.MarkedLinearRadicalPGroupR6
