import Feit.E8A4OriginalLatticeCoordinatesR50

/-! Character cokernel for the SAME original self-dual lattice.
This transports the existing ambient/glued quotient through the two
original glue orientations. It is distinct from L/rootPair, and does not
construct a group scheme or infer a scheme kernel from geometric points. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8A4OriginalAmbientQuotientR57
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open E8A4OriginalSelfDualGlueR50 E8A4OriginalNegativeGlueR50
open E8A4OriginalLatticeCoordinatesR50

private theorem negativeGlued_map :
    negativeGlued.map negateSecond.toAddMonoidHom = glued := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨negateSecond.symm x, ?_, negateSecond.apply_symm_apply x⟩
    change negateSecond (negateSecond.symm x) ∈ glued
    simpa only [negateSecond.apply_symm_apply] using hx

/-- The actual character-lattice cokernel, with its original orientation
selected internally by the retained self-duality theorem. -/
def originalAmbientQuotientEquiv (L : AddSubgroup WeightPair)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair,
      x ∈ L ↔ ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ)) :
    WeightPair ⧸ L ≃+ ZMod 5 := by
  classical
  by_cases hl : L = glued
  · subst L
    exact ambientQuotientEquiv
  · have hn : L = negativeGlued := by
      rcases original_self_dual_lattice_preimage L hroot hself with h | h
      · exact False.elim (hl (h.trans positive_preimage))
      · exact h.trans negative_preimage
    subst L
    exact (QuotientAddGroup.congr negativeGlued glued negateSecond
      negativeGlued_map).trans ambientQuotientEquiv

/-- Index five of the original character inclusion L -> WeightPair. -/
theorem original_ambient_quotient_card (L : AddSubgroup WeightPair)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair,
      x ∈ L ↔ ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ)) :
    Nat.card (WeightPair ⧸ L) = 5 := by
  rw [Nat.card_congr (originalAmbientQuotientEquiv L hroot hself).toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]

end Feit.E8A4OriginalAmbientQuotientR57
