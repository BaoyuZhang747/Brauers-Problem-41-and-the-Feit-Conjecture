import Feit.TypeA4LatticeOppositionR20
import Feit.TypeA4PairQuotientQuarterTurnR20

/-! The positive lift of the quarter-turn on the original glued A4 pair.
Reversal in the second factor corrects the quarter-turn's negative roots.
The same quotient automorphism still acts by two on its existing coordinate.
Weyl-group and finite-group attachment remain separate. -/
noncomputable section
namespace Feit.TypeA4PairPositiveLiftR20
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20
open TypeA4LatticeOppositionR20 TypeA4LatticeRationalFormR20
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20
open TypeA4PairQuotientQuarterTurnR20

def positiveLift : WeightPair ≃+ WeightPair where
  toFun x := (x.2, opposition x.1)
  invFun x := (opposition x.2, x.1)
  left_inv x := by simp only [opposition_twice]
  right_inv x := by simp only [opposition_twice]
  map_add' x y := Prod.ext rfl (map_add opposition x.1 y.1)

theorem positiveLift_apply (x : WeightPair) :
    positiveLift x = (x.2, opposition x.1) := rfl

theorem positiveLift_symm_apply (x : WeightPair) :
    positiveLift.symm x = (opposition x.2, x.1) := rfl

theorem positiveLift_as_corrected_quarterTurn (x : WeightPair) :
    positiveLift x = ((quarterTurn x).1, reversal (quarterTurn x).2) := by
  change (x.2, -reversal x.1) = (x.2, reversal (-x.1))
  rw [map_neg]

theorem positiveLift_twice (x : WeightPair) :
    positiveLift (positiveLift x) = (opposition x.1, opposition x.2) := rfl

theorem positiveLift_four : positiveLift.toEquiv ^ 4 = 1 := by
  apply Equiv.ext
  intro x
  change positiveLift (positiveLift (positiveLift (positiveLift x))) = x
  rw [positiveLift_twice, positiveLift_twice]
  simp only [opposition_twice]

theorem positiveLift_mem (x : WeightPair) (hx : x ∈ glued) :
    positiveLift x ∈ glued := by
  have h := (mem_glued x).mp hx
  apply (mem_glued _).mpr
  change discriminant (opposition x.1) = 2 * discriminant x.2
  rw [opposition_discriminant, h, ← mul_assoc]
  have h22 : (2 : ZMod 5) * 2 = -1 := by decide
  rw [h22, neg_one_mul]

theorem positiveLift_symm_mem (x : WeightPair) (hx : x ∈ glued) :
    positiveLift.symm x ∈ glued := by
  have h := (mem_glued x).mp hx
  apply (mem_glued _).mpr
  change discriminant x.1 = 2 * discriminant (opposition x.2)
  rw [opposition_discriminant, h, mul_neg, ← mul_assoc]
  have h22 : (2 : ZMod 5) * 2 = -1 := by decide
  rw [h22, neg_one_mul, neg_neg]

def gluedPositiveLift : glued ≃+ glued where
  toFun x := ⟨positiveLift x.val, positiveLift_mem x.val x.property⟩
  invFun x := ⟨positiveLift.symm x.val, positiveLift_symm_mem x.val x.property⟩
  left_inv x := Subtype.ext (positiveLift.symm_apply_apply x.val)
  right_inv x := Subtype.ext (positiveLift.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add positiveLift x.val y.val)

theorem gluedPositiveLift_value (x : glued) :
    (gluedPositiveLift x).val = (x.val.2, opposition x.val.1) := rfl

theorem gluedPositiveLift_four : gluedPositiveLift.toEquiv ^ 4 = 1 := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  change positiveLift (positiveLift (positiveLift (positiveLift x.val))) = x.val
  exact Equiv.congr_fun positiveLift_four x.val

theorem positiveLift_form (x y : WeightPair) :
    form (positiveLift x).1 (positiveLift y).1 +
      form (positiveLift x).2 (positiveLift y).2 =
        form x.1 y.1 + form x.2 y.2 := by
  change form x.2 y.2 + form (opposition x.1) (opposition y.1) = _
  rw [opposition_form, add_comm]

theorem positiveLift_root_left (i j : Fin 5) :
    positiveLift (root (Fin 5) i j, 0) = (0, root (Fin 5) j.rev i.rev) := by
  change (0, opposition (root (Fin 5) i j)) = _
  rw [opposition_root]

theorem positiveLift_root_right (i j : Fin 5) :
    positiveLift (0, root (Fin 5) i j) = (root (Fin 5) i j, 0) := by
  change (root (Fin 5) i j, opposition 0) = _
  rw [map_zero]

theorem positiveLift_simple_left (i : Fin 4) :
    positiveLift (root (Fin 5) i.castSucc i.succ, 0) =
      (0, root (Fin 5) i.rev.castSucc i.rev.succ) := by
  rw [positiveLift_root_left, Fin.rev_succ, Fin.rev_castSucc]

theorem positiveLift_simple_right (i : Fin 4) :
    positiveLift (0, root (Fin 5) i.castSucc i.succ) =
      (root (Fin 5) i.castSucc i.succ, 0) :=
  positiveLift_root_right i.castSucc i.succ

def PositivePairRoot (x : WeightPair) : Prop :=
  (∃ i j : Fin 5, i < j ∧ x = (root (Fin 5) i j, 0)) ∨
    (∃ i j : Fin 5, i < j ∧ x = (0, root (Fin 5) i j))

theorem positiveLift_positive (x : WeightPair) (hx : PositivePairRoot x) :
    PositivePairRoot (positiveLift x) := by
  rcases hx with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact Or.inr ⟨j.rev, i.rev, Fin.rev_lt_rev.mpr hij, positiveLift_root_left i j⟩
  · exact Or.inl ⟨i, j, hij, positiveLift_root_right i j⟩

theorem quotientQuarterTurn_positive_mk (x : glued) :
    quotientQuarterTurn (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      QuotientAddGroup.mk' (rootPair.comap glued.subtype) (gluedPositiveLift x) := by
  apply coordinate.injective
  rw [quotientQuarterTurn_coordinate, coordinate_mk, coordinate_mk]
  change 2 * discriminant x.val.1 = discriminant x.val.2
  exact ((mem_glued x.val).mp x.property).symm

theorem positiveLift_quotient_coordinate (x : glued) :
    coordinate (QuotientAddGroup.mk' (rootPair.comap glued.subtype) (gluedPositiveLift x)) =
      2 * coordinate (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) := by
  rw [← quotientQuarterTurn_positive_mk, quotientQuarterTurn_coordinate]

theorem positiveLift_as_right_corrected_quarterTurn (x : WeightPair) :
    positiveLift x = quarterTurn (reversal x.1, x.2) := rfl

theorem positiveLift_power_positive (n : ℕ) (x : WeightPair) (hx : PositivePairRoot x) :
    PositivePairRoot ((positiveLift.toEquiv ^ n) x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ]
    change PositivePairRoot ((positiveLift.toEquiv ^ n) (positiveLift x))
    exact ih (positiveLift x) (positiveLift_positive x hx)

end Feit.TypeA4PairPositiveLiftR20
