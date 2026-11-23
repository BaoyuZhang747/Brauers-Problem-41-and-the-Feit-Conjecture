import Feit.ActualJordanModelUniquenessR3

/-! Reordering actual Jordan strings preserves their actual operator model.
The coordinate equivalence and intertwining are constructed, not inferred
from equality of numerical kernel profiles. -/

noncomputable section
namespace Feit.JordanStringReindexR3
open CenteredJordanSumR2 JordanStringMatricesR2
open scoped Matrix BigOperators

variable (K : Type*) [Field K]
    {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (lengths : S → ℕ) (lengths' : T → ℕ) (e : T ≃ S)
    (hlen : ∀ t, lengths' t = lengths (e t))

def indexEquiv : Index lengths' ≃ Index lengths :=
  Equiv.sigmaCongr e (fun t => finCongr (hlen t))

@[simp] theorem indexEquiv_apply (t : T) (i : Fin (lengths' t)) :
    indexEquiv lengths lengths' e hlen ⟨t, i⟩ = ⟨e t, finCongr (hlen t) i⟩ := rfl

theorem shift_entry (i j : Index lengths') :
    shiftOperator lengths' K i j =
      shiftOperator lengths K (indexEquiv lengths lengths' e hlen i)
        (indexEquiv lengths lengths' e hlen j) := by
  rcases i with ⟨s, i⟩
  rcases j with ⟨t, j⟩
  by_cases hst : s = t
  · subst t
    simp [shiftOperator, Matrix.blockDiagonal'_apply, shift, translation]
  · have he : e s ≠ e t := fun h => hst (e.injective h)
    simp [shiftOperator, Matrix.blockDiagonal'_apply, hst, he]

def coordinates : (Index lengths → K) ≃ₗ[K] (Index lengths' → K) :=
  LinearEquiv.funCongrLeft K K (indexEquiv lengths lengths' e hlen)

theorem coordinates_intertwines (v : Index lengths → K) :
    coordinates K lengths lengths' e hlen ((shiftOperator lengths K).mulVecLin v) =
      (shiftOperator lengths' K).mulVecLin (coordinates K lengths lengths' e hlen v) := by
  funext i
  change (∑ j, shiftOperator lengths K (indexEquiv lengths lengths' e hlen i) j * v j) =
    ∑ j, shiftOperator lengths' K i j * v (indexEquiv lengths lengths' e hlen j)
  rw [← (indexEquiv lengths lengths' e hlen).sum_comp
    (fun j => shiftOperator lengths K (indexEquiv lengths lengths' e hlen i) j * v j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [shift_entry K lengths lengths' e hlen i j]

variable {V : Type*} [AddCommGroup V] [Module K V]

include e hlen in
theorem model_reindex (f : Module.End K V)
    (h : ActualJordanModelUniquenessR3.HasStringModel K f lengths) :
    ActualJordanModelUniquenessR3.HasStringModel K f lengths' := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b.trans (coordinates K lengths lengths' e hlen), ?_⟩
  intro v
  change coordinates K lengths lengths' e hlen (b (f v)) = _
  rw [hb]
  exact coordinates_intertwines K lengths lengths' e hlen (b v)

end Feit.JordanStringReindexR3
