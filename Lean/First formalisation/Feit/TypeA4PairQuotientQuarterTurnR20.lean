import Feit.TypeA4PairQuarterTurnR20
import Mathlib.GroupTheory.OrderOfElement

/-! The SAME actual quarter-turn induces multiplication by two on the
index-five quotient of the glued lattice by its root pair. The quotient
coordinates are the existing proved equivalence, not a new lattice model.
No Weyl-group or field-automorphism attachment is asserted. -/
noncomputable section
namespace Feit.TypeA4PairQuotientQuarterTurnR20
open TypeA4PairGlueLatticeR20 TypeA4LatticeDiscriminantR20
open TypeA4PairQuarterTurnR20

abbrev GlueQuotient := glued ⧸ rootPair.comap glued.subtype

def coordinate : GlueQuotient ≃+ ZMod 5 :=
  glueQuotientEquiv.trans glueCoordinateEquiv

theorem coordinate_mk (x : glued) :
    coordinate (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      discriminant x.val.1 := rfl

def multiplyTwo : ZMod 5 ≃+ ZMod 5 where
  toFun x := 2 * x
  invFun x := 3 * x
  left_inv x := by
    change 3 * (2 * x) = x
    have h : (3 : ZMod 5) * 2 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  right_inv x := by
    change 2 * (3 * x) = x
    have h : (2 : ZMod 5) * 3 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  map_add' _ _ := mul_add _ _ _

def quotientQuarterTurn : GlueQuotient ≃+ GlueQuotient :=
  coordinate.trans (multiplyTwo.trans coordinate.symm)

theorem quotientQuarterTurn_coordinate (x : GlueQuotient) :
    coordinate (quotientQuarterTurn x) = 2 * coordinate x := by
  change coordinate (coordinate.symm (2 * coordinate x)) = _
  exact coordinate.apply_symm_apply _

theorem quotientQuarterTurn_mk (x : glued) :
    quotientQuarterTurn (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      QuotientAddGroup.mk' (rootPair.comap glued.subtype) (gluedQuarterTurn x) := by
  apply coordinate.injective
  rw [quotientQuarterTurn_coordinate, coordinate_mk, coordinate_mk]
  change 2 * discriminant x.val.1 = discriminant x.val.2
  exact ((mem_glued x.val).mp x.property).symm

theorem quotientQuarterTurn_power_coordinate (n : ℕ) (x : GlueQuotient) :
    coordinate ((quotientQuarterTurn.toEquiv ^ n) x) =
      (2 : ZMod 5) ^ n * coordinate x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change coordinate ((quotientQuarterTurn.toEquiv ^ n) (quotientQuarterTurn x)) =
      (2 : ZMod 5) ^ (n + 1) * coordinate x
    rw [ih, quotientQuarterTurn_coordinate, pow_succ, mul_assoc]

theorem quotientQuarterTurn_four : quotientQuarterTurn.toEquiv ^ 4 = 1 := by
  apply Equiv.ext
  intro x
  apply coordinate.injective
  change coordinate ((quotientQuarterTurn.toEquiv ^ 4) x) = coordinate x
  rw [quotientQuarterTurn_power_coordinate]
  have h : (2 : ZMod 5) ^ 4 = 1 := by decide
  rw [h, one_mul]

theorem quotientQuarterTurn_square_ne_one :
    quotientQuarterTurn.toEquiv ^ 2 ≠ 1 := by
  intro h
  have hv := congrArg
    (fun e : Equiv.Perm GlueQuotient => coordinate (e (coordinate.symm 1))) h
  change coordinate ((quotientQuarterTurn.toEquiv ^ 2) (coordinate.symm 1)) =
    coordinate (coordinate.symm 1) at hv
  rw [quotientQuarterTurn_power_coordinate, coordinate.apply_symm_apply, mul_one] at hv
  exact (by decide : (2 : ZMod 5) ^ 2 ≠ 1) hv

theorem quotientQuarterTurn_order : orderOf quotientQuarterTurn.toEquiv = 4 := by
  have h : orderOf quotientQuarterTurn.toEquiv = (2 : ℕ) ^ (1 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa using quotientQuarterTurn_square_ne_one)
      (by simpa using quotientQuarterTurn_four)
  simpa using h

end Feit.TypeA4PairQuotientQuarterTurnR20
