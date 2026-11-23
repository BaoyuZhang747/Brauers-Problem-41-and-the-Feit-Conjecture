import Feit.TypeA4PairGlueLatticeR20
import Feit.TypeA4LatticeRationalFormR20

/-! The literal quarter-turn on the existing pair of weight lattices restricts
to its actual glue preimage and preserves the sum of the two rational forms.
No identification with an E8 lattice or a field automorphism is assumed. -/
noncomputable section
namespace Feit.TypeA4PairQuarterTurnR20
open TypeA4PairGlueLatticeR20 TypeA4LatticeDiscriminantR20
open TypeA4LatticeRationalFormR20

def quarterTurn : WeightPair ≃+ WeightPair where
  toFun x := (x.2, -x.1)
  invFun x := (-x.2, x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · exact neg_add x.1 y.1

theorem quarterTurn_apply (x : WeightPair) :
    quarterTurn x = (x.2, -x.1) := rfl

theorem quarterTurn_symm_apply (x : WeightPair) :
    quarterTurn.symm x = (-x.2, x.1) := rfl

theorem quarterTurn_mem (x : WeightPair) (hx : x ∈ glued) :
    quarterTurn x ∈ glued := by
  have h := (mem_glued x).mp hx
  apply (mem_glued _).mpr
  change discriminant (-x.1) = 2 * discriminant x.2
  rw [map_neg, h, ← mul_assoc]
  have h22 : (2 : ZMod 5) * 2 = -1 := by decide
  rw [h22, neg_one_mul]

theorem quarterTurn_symm_mem (x : WeightPair) (hx : x ∈ glued) :
    quarterTurn.symm x ∈ glued := by
  have h := (mem_glued x).mp hx
  apply (mem_glued _).mpr
  change discriminant x.1 = 2 * discriminant (-x.2)
  rw [map_neg, h, mul_neg, ← mul_assoc]
  have h22 : (2 : ZMod 5) * 2 = -1 := by decide
  rw [h22, neg_one_mul, neg_neg]

theorem quarterTurn_twice (x : WeightPair) :
    quarterTurn (quarterTurn x) = -x := rfl

theorem quarterTurn_four : quarterTurn.toEquiv ^ 4 = 1 := by
  apply Equiv.ext
  intro x
  change quarterTurn (quarterTurn (quarterTurn (quarterTurn x))) = x
  rw [quarterTurn_twice, quarterTurn_twice, neg_neg]

def gluedQuarterTurn : glued ≃+ glued where
  toFun x := ⟨quarterTurn x.val, quarterTurn_mem x.val x.property⟩
  invFun x := ⟨quarterTurn.symm x.val, quarterTurn_symm_mem x.val x.property⟩
  left_inv x := Subtype.ext (quarterTurn.symm_apply_apply x.val)
  right_inv x := Subtype.ext (quarterTurn.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add quarterTurn x.val y.val)

theorem gluedQuarterTurn_value (x : glued) :
    (gluedQuarterTurn x).val = (x.val.2, -x.val.1) := rfl

theorem gluedQuarterTurn_symm_value (x : glued) :
    (gluedQuarterTurn.symm x).val = (-x.val.2, x.val.1) := rfl

theorem gluedQuarterTurn_twice (x : glued) :
    gluedQuarterTurn (gluedQuarterTurn x) = -x :=
  Subtype.ext (quarterTurn_twice x.val)

theorem gluedQuarterTurn_four : gluedQuarterTurn.toEquiv ^ 4 = 1 := by
  apply Equiv.ext
  intro x
  change gluedQuarterTurn (gluedQuarterTurn (gluedQuarterTurn (gluedQuarterTurn x))) = x
  rw [gluedQuarterTurn_twice, gluedQuarterTurn_twice, neg_neg]

theorem quarterTurn_form (x y : WeightPair) :
    form (quarterTurn x).1 (quarterTurn y).1 +
      form (quarterTurn x).2 (quarterTurn y).2 =
        form x.1 y.1 + form x.2 y.2 := by
  change form x.2 y.2 + form (-x.1) (-y.1) = _
  simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]
  exact add_comm _ _

theorem gluedQuarterTurn_form (x y : glued) :
    form (gluedQuarterTurn x).val.1 (gluedQuarterTurn y).val.1 +
      form (gluedQuarterTurn x).val.2 (gluedQuarterTurn y).val.2 =
        form x.val.1 y.val.1 + form x.val.2 y.val.2 :=
  quarterTurn_form x.val y.val

end Feit.TypeA4PairQuarterTurnR20
