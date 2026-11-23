import Feit.WeightedZeroGradeBlocksR3

/-! A permutation preserving equality of weights induces a permutation of
the literal weight range and actual equivalences of the corresponding
fibres. The equivalences are restrictions of the original permutation,
not arbitrary dimension identifications. -/

noncomputable section
namespace Feit.WeightFiberPermutationR6
open WeightedZeroGradeBlocksR3 (Weight Fiber)

variable (I : Type*) (w : I → ℤ)

def weightImage (e : Equiv.Perm I) (a : Weight w) : Weight w :=
  ⟨w (e (Classical.choose a.property)), ⟨e (Classical.choose a.property), rfl⟩⟩

theorem weightImage_value (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a : Weight w) (i : Fiber w a) :
    (weightImage I w e a).val=w (e i.val) :=
  (he _ _).mpr ((Classical.choose_spec a.property).trans i.property.symm)

theorem weightImage_bijective (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j) :
    Function.Bijective (weightImage I w e) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    have hv := congrArg Subtype.val hab
    change w (e (Classical.choose a.property))=w (e (Classical.choose b.property)) at hv
    exact (Classical.choose_spec a.property).symm.trans
      (((he _ _).mp hv).trans (Classical.choose_spec b.property))
  · rintro ⟨a, i, rfl⟩
    refine ⟨⟨w (e.symm i), ⟨e.symm i, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact (weightImage_value I w e he _ ⟨e.symm i, rfl⟩).trans
      (congrArg w (e.apply_symm_apply i))

def weightPermutation (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j) : Equiv.Perm (Weight w) :=
  Equiv.ofBijective (weightImage I w e) (weightImage_bijective I w e he)

theorem weightPermutation_value (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a : Weight w) (i : Fiber w a) :
    (weightPermutation I w e he a).val=w (e i.val) :=
  weightImage_value I w e he a i

def fiberEquiv (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a b : Weight w) (hab : weightPermutation I w e he a=b) :
    Fiber w a ≃ Fiber w b where
  toFun i := ⟨e i.val, (weightPermutation_value I w e he a i).symm.trans
    (congrArg Subtype.val hab)⟩
  invFun j := ⟨e.symm j.val, by
    have hp := weightPermutation_value I w e he a
      ⟨Classical.choose a.property, Classical.choose_spec a.property⟩
    have hh : w (e (e.symm j.val))=w (e (Classical.choose a.property)) :=
      (congrArg w (e.apply_symm_apply j.val)).trans
        (j.property.trans ((congrArg Subtype.val hab).symm.trans hp))
    exact ((he _ _).mp hh).trans (Classical.choose_spec a.property)⟩
  left_inv i := Subtype.ext (e.symm_apply_apply i.val)
  right_inv j := Subtype.ext (e.apply_symm_apply j.val)

theorem fiberEquiv_value (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a b : Weight w) (hab : weightPermutation I w e he a=b) (i : Fiber w a) :
    (fiberEquiv I w e he a b hab i).val=e i.val := rfl

theorem fiberEquiv_symm_value (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a b : Weight w) (hab : weightPermutation I w e he a=b) (i : Fiber w b) :
    ((fiberEquiv I w e he a b hab).symm i).val=e.symm i.val := rfl

theorem fiber_card [Fintype I] (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a b : Weight w) (hab : weightPermutation I w e he a=b) :
    Fintype.card (Fiber w a)=Fintype.card (Fiber w b) :=
  Fintype.card_congr (fiberEquiv I w e he a b hab)

end Feit.WeightFiberPermutationR6
