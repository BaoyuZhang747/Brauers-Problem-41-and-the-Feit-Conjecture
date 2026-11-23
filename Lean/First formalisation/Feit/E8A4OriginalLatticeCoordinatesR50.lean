import Feit.E8A4OriginalSelfDualGlueR50
import Feit.E8A4OriginalNegativeGlueR50

/-! The same original self-dual lattice is normalized by identity or by
negating its second factor. Its root quotient and original quarter-turn
are carried along together. Neither a glue orientation nor an equivalence
of the original lattice quotient is an input. -/
noncomputable section
namespace Feit.E8A4OriginalLatticeCoordinatesR50
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairQuarterTurnR20 TypeA4PairQuotientQuarterTurnR20
open E8A4OriginalIsotropicGlueR50 E8A4OriginalSelfDualGlueR50
open E8A4OriginalNegativeGlueR50

theorem positive_preimage : (slopeLine 2).comap pairDiscriminant = glued := by
  ext x
  rfl

theorem negative_preimage : (slopeLine 3).comap pairDiscriminant = negativeGlued := by
  ext x
  exact (mem_negativeGlued x).symm

/-- Constructed output data, never a cited source dictionary. -/
structure Normalization (L : AddSubgroup WeightPair) where
  equivalence : L ≃+ glued
  roots : (rootPair.comap L.subtype).map equivalence.toAddMonoidHom =
    rootPair.comap glued.subtype
  turn : L ≃+ L
  turn_value : ∀ x : L, (turn x).val = (x.val.2, -x.val.1)
  turn_conjugation :
    (∀ x : L, equivalence (turn x) = gluedQuarterTurn (equivalence x)) ∨
    (∀ x : L, equivalence (turn x) = gluedQuarterTurn.symm (equivalence x))
  coordinate_value :
    (∀ x : L, (equivalence x).val = x.val) ∨
    (∀ x : L, (equivalence x).val = negateSecond x.val)

def originalNormalization (L : AddSubgroup WeightPair) (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair,
      x ∈ L ↔ ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ)) : Normalization L := by
  classical
  by_cases hl : L = glued
  · subst L
    refine ⟨AddEquiv.refl glued, ?_, gluedQuarterTurn, ?_, Or.inl (fun _ => rfl),
      Or.inl (fun _ => rfl)⟩
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    · intro x
      rfl
  · have hn : L = negativeGlued := by
      rcases original_self_dual_lattice_preimage L hroot hself with h | h
      · exact False.elim (hl (h.trans positive_preimage))
      · exact h.trans negative_preimage
    subst L
    exact ⟨negativeEquiv, negativeRootPair_map, negativeQuarterTurn,
      negativeQuarterTurn_value, Or.inr original_negative_turn_conjugation,
      Or.inr (fun _ => rfl)⟩

namespace Normalization
variable {L : AddSubgroup WeightPair} (N : Normalization L)

def quotientEquiv : L ⧸ rootPair.comap L.subtype ≃+ GlueQuotient :=
  QuotientAddGroup.congr (rootPair.comap L.subtype) (rootPair.comap glued.subtype)
    N.equivalence N.roots

theorem quotientEquiv_mk (x : L) :
    N.quotientEquiv (QuotientAddGroup.mk' (rootPair.comap L.subtype) x) =
      QuotientAddGroup.mk' (rootPair.comap glued.subtype) (N.equivalence x) := rfl

include N in
theorem original_quotient_card : Nat.card (L ⧸ rootPair.comap L.subtype) = 5 :=
  (Nat.card_congr N.quotientEquiv.toEquiv).trans glue_quotient_card

theorem original_turn_square (x : L) : N.turn (N.turn x) = -x := by
  apply Subtype.ext
  rw [N.turn_value, N.turn_value]
  rfl

end Normalization

set_option pp.maxSteps 20000 in
#check positive_preimage
set_option pp.maxSteps 20000 in
#check negative_preimage
set_option pp.maxSteps 20000 in
#check Normalization
set_option pp.maxSteps 20000 in
#check Normalization.mk
set_option pp.maxSteps 20000 in
#check originalNormalization
set_option pp.maxSteps 20000 in
#check Normalization.quotientEquiv
set_option pp.maxSteps 20000 in
#check Normalization.quotientEquiv_mk
set_option pp.maxSteps 20000 in
#check Normalization.original_quotient_card
set_option pp.maxSteps 20000 in
#check Normalization.original_turn_square
end Feit.E8A4OriginalLatticeCoordinatesR50
