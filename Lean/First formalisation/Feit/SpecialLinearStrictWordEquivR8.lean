import Feit.SpecialLinearStrictPolynomialR8

/-! The graph/permutation part of the literal strict polynomial word is an
actual group equivalence on every coefficient ring. The inverse is constructed
from the original matrix entries, not from a pointwise image hypothesis. -/
noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictWordEquivR8
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6
open SpecialLinearStrictPolynomialR8
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def ambient (b : Bool) (e : Equiv.Perm I) (A : Type u) [CommRing A] :
    MulAut (SpecialLinearGroup I A) :=
  (if b then SpecialLinearCorrectedGraphR6.inverseTranspose I A else MulEquiv.refl _).trans
    (SpecialLinearCorrectedGraphR6.reindex I A e)

theorem ambient_reverse (b : Bool) (e : Equiv.Perm I) (A : Type u) [CommRing A]
    (g : SpecialLinearGroup I A) : ambient I b e.symm A (ambient I b e A g)=g := by
  cases b
  · change SpecialLinearCorrectedGraphR6.reindex I A e.symm
      (SpecialLinearCorrectedGraphR6.reindex I A e g)=g
    rw [←SpecialLinearPolynomialActionsR8.reindex_mul]
    have he : e.symm*e=1 := by change e⁻¹*e=1; exact inv_mul_cancel e
    rw [he,SpecialLinearPolynomialActionsR8.reindex_one]
  · change SpecialLinearCorrectedGraphR6.reindex I A e.symm
      (SpecialLinearCorrectedGraphR6.inverseTranspose I A
        (SpecialLinearCorrectedGraphR6.reindex I A e
          (SpecialLinearCorrectedGraphR6.inverseTranspose I A g)))=g
    rw [SpecialLinearPolynomialActionsR8.graph_reindex,
      SpecialLinearPolynomialActionsR8.graph_square,←SpecialLinearPolynomialActionsR8.reindex_mul]
    have he : e.symm*e=1 := by change e⁻¹*e=1; exact inv_mul_cancel e
    rw [he,SpecialLinearPolynomialActionsR8.reindex_one]

def transform (w : I → ℤ) (b : Bool) (e : Equiv.Perm I) (A : Type u) [CommRing A] :
    strictKernel I w A →* strictKernel I (targetWeight I w b e) A :=
  (reindex I (signedWeight I w b) e A).comp (optionalGraph I w b A)

theorem transform_val (w : I → ℤ) (b : Bool) (e : Equiv.Perm I)
    (A : Type u) [CommRing A] (g : strictKernel I w A) :
    underlying I (targetWeight I w b e) A (transform I w b e A g)=
      ambient I b e A (underlying I w A g) := by cases b <;> rfl

def reverse (w : I → ℤ) (b : Bool) (e : Equiv.Perm I)
    (A : Type u) [CommRing A] (g : strictKernel I (targetWeight I w b e) A) :
    strictKernel I w A :=
  ofEntries I w A (ambient I b e.symm A (underlying I (targetWeight I w b e) A g)) (by
    intro i j hij
    cases b
    · change g.val.val.val (e i) (e j)=(1 : Matrix I I A) i j
      have hh := kernel_entry I (targetWeight I w false e) A g (e i) (e j) (by
        simpa only [targetWeight_apply,Bool.false_eq_true,↓reduceIte] using hij)
      simpa only [Matrix.one_apply,Equiv.apply_eq_iff_eq] using hh
    · change (g⁻¹).val.val.val (e j) (e i)=(1 : Matrix I I A) i j
      have hh := kernel_entry I (targetWeight I w true e) A (g⁻¹) (e j) (e i) (by
        simpa only [targetWeight_apply,↓reduceIte] using neg_le_neg hij)
      simpa only [Matrix.one_apply,Equiv.apply_eq_iff_eq,eq_comm] using hh)

def equiv (w : I → ℤ) (b : Bool) (e : Equiv.Perm I) (A : Type u) [CommRing A] :
    strictKernel I w A ≃* strictKernel I (targetWeight I w b e) A where
  toFun := transform I w b e A
  invFun := reverse I w b e A
  left_inv g := by
    apply underlying_injective I w A
    change ambient I b e.symm A
      (underlying I (targetWeight I w b e) A (transform I w b e A g))=_
    rw [transform_val,ambient_reverse]
  right_inv g := by
    apply underlying_injective I (targetWeight I w b e) A
    rw [transform_val]
    change ambient I b e A (ambient I b e.symm A (underlying I _ A g))=_
    exact ambient_reverse I b e.symm A _
  map_mul' := (transform I w b e A).map_mul

theorem transform_natural (w : I → ℤ) (b : Bool) (e : Equiv.Perm I)
    (A B : Type u) [CommRing A] [CommRing B] (f : A →+* B) (g : strictKernel I w A) :
    kernelMap I (targetWeight I w b e) f (transform I w b e A g)=
      transform I w b e B (kernelMap I w f g) := by
  apply underlying_injective I (targetWeight I w b e) B
  change SpecialLinearGroup.map f
    (underlying I (targetWeight I w b e) A (transform I w b e A g))=_
  rw [transform_val,transform_val]
  cases b <;> simp only [ambient,↓reduceIte,MulEquiv.trans_apply,MulEquiv.refl_apply,
    SpecialLinearPolynomialActionsR8.reindex_natural,SpecialLinearPolynomialActionsR8.graph_natural]
  all_goals rfl

end Feit.SpecialLinearStrictWordEquivR8
