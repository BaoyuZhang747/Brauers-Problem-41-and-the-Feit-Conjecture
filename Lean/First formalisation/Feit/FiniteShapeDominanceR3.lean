import Feit.FiniteHomogeneousSymmetricR3
import Mathlib.Data.Fintype.Card

/-! Literal dominance on finite padded partition rows. Strict dominance is a
well-founded transitive relation because the actual shape set is finite; its
antisymmetry is proved by differences of successive row-rowPrefix sums.
-/
noncomputable section
open scoped BigOperators
namespace Feit.FiniteShapeDominanceR3
open FiniteHomogeneousSymmetricR3
variable {n d : ℕ}

def paddedRow (μ : Shapes n d) (i : ℕ) : ℕ :=
  if h : i < n then rows μ ⟨i,h⟩ else 0

@[simp] theorem paddedRow_fin (μ : Shapes n d) (i : Fin n) :
    paddedRow μ i.val = rows μ i := by simp [paddedRow, i.isLt]

def rowPrefix (μ : Shapes n d) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, paddedRow μ i

def Dominates (ν μ : Shapes n d) : Prop := ∀ k, rowPrefix μ k ≤ rowPrefix ν k

theorem dominates_refl (μ : Shapes n d) : Dominates μ μ := fun _ => le_rfl

theorem dominates_trans {κ ν μ : Shapes n d} (hκν : Dominates κ ν)
    (hνμ : Dominates ν μ) : Dominates κ μ := fun k => (hνμ k).trans (hκν k)

theorem dominates_antisymm {ν μ : Shapes n d} (hνμ : Dominates ν μ)
    (hμν : Dominates μ ν) : ν = μ := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hp : rowPrefix ν i.val = rowPrefix μ i.val := le_antisymm (hμν i.val) (hνμ i.val)
  have hs : rowPrefix ν (i.val+1) = rowPrefix μ (i.val+1) :=
    le_antisymm (hμν (i.val+1)) (hνμ (i.val+1))
  simp only [rowPrefix, Finset.sum_range_succ] at hs
  change rowPrefix ν i.val + paddedRow ν i.val = rowPrefix μ i.val + paddedRow μ i.val at hs
  rw [hp] at hs
  simpa only [paddedRow_fin, rows] using Nat.add_left_cancel hs

/-- μ is a genuinely strictly lower partition than ν in dominance. -/
def StrictDominance (μ ν : Shapes n d) : Prop := Dominates ν μ ∧ μ ≠ ν

theorem strictDominance_trans {μ ν κ : Shapes n d}
    (hμν : StrictDominance μ ν) (hνκ : StrictDominance ν κ) : StrictDominance μ κ := by
  refine ⟨dominates_trans hνκ.1 hμν.1, ?_⟩
  intro he
  subst κ
  exact hμν.2 (dominates_antisymm hνκ.1 hμν.1)

theorem strictDominance_irrefl (μ : Shapes n d) : ¬ StrictDominance μ μ :=
  fun h => h.2 rfl

instance : IsTrans (Shapes n d) StrictDominance := ⟨fun _ _ _ => strictDominance_trans⟩
instance : Std.Irrefl (StrictDominance (n:=n) (d:=d)) := ⟨strictDominance_irrefl⟩

theorem strictDominance_wellFounded : WellFounded (StrictDominance (n:=n) (d:=d)) :=
  Finite.wellFounded_of_trans_of_irrefl _

end Feit.FiniteShapeDominanceR3

