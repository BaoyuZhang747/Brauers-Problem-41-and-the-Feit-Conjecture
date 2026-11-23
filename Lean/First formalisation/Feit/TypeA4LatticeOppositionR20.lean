import Feit.TypeADiagonalFrobeniusR8
import Feit.TypeA4LatticeRationalFormR20
import Mathlib.Data.Fin.Rev

/-! Coordinate reversal and opposition on the original A4 weight quotient.
The map reuses the existing descended character pullback. Its action on
literal roots, discriminant and rational form is proved here; no Weyl-group
or finite-group attachment is supplied. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4LatticeOppositionR20
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8
open TypeA4LatticeDiscriminantR20 TypeA4LatticeRationalFormR20

theorem pullback_twice (x : Character (Fin 5)) :
    characterPullback (Fin 5) Fin.revPerm 1
      (characterPullback (Fin 5) Fin.revPerm 1 x) = x := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  change characterPullback (Fin 5) Fin.revPerm 1
    (characterPullback (Fin 5) Fin.revPerm 1 (classOf (Fin 5) a)) = classOf (Fin 5) a
  simp only [characterPullback_class, one_mul, Fin.revPerm_apply, Fin.rev_rev]

def reversal : Character (Fin 5) ≃+ Character (Fin 5) where
  toFun := characterPullback (Fin 5) Fin.revPerm 1
  invFun := characterPullback (Fin 5) Fin.revPerm 1
  left_inv := pullback_twice
  right_inv := pullback_twice
  map_add' := map_add (characterPullback (Fin 5) Fin.revPerm 1)

theorem reversal_classOf (a : Fin 5 → ℤ) :
    reversal (classOf (Fin 5) a) = classOf (Fin 5) (fun i => a i.rev) := by
  change classOf (Fin 5) (fun i => 1 * a (Fin.revPerm i)) = _
  simp only [one_mul, Fin.revPerm_apply]

theorem reversal_twice (x : Character (Fin 5)) : reversal (reversal x) = x :=
  pullback_twice x

theorem reversal_discriminant (x : Character (Fin 5)) :
    discriminant (reversal x) = discriminant x := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  change discriminant (reversal (classOf (Fin 5) a)) = discriminant (classOf (Fin 5) a)
  rw [reversal_classOf]
  exact discriminant_permuted_class Fin.revPerm a

theorem reversal_root (i j : Fin 5) :
    reversal (root (Fin 5) i j) = root (Fin 5) i.rev j.rev := by
  rw [root, reversal_classOf, root]
  apply congrArg (classOf (Fin 5))
  funext k
  simp only [Pi.sub_apply, Pi.single_apply, Fin.rev_eq_iff]

theorem reversal_form (x y : Character (Fin 5)) :
    form (reversal x) (reversal y) = form x y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range y
  change form (reversal (classOf (Fin 5) a)) (reversal (classOf (Fin 5) b)) =
    form (classOf (Fin 5) a) (classOf (Fin 5) b)
  rw [reversal_classOf, reversal_classOf, form_classOf, form_classOf]
  have hs (f : Fin 5 → ℚ) : (∑ i : Fin 5, f i.rev) = ∑ i, f i :=
    Equiv.sum_comp Fin.revPerm f
  rw [hs (fun i => (a i : ℚ) * (b i : ℚ)),
    hs (fun i => (a i : ℚ)), hs (fun i => (b i : ℚ))]

def opposition : Character (Fin 5) ≃+ Character (Fin 5) where
  toFun x := -reversal x
  invFun x := -reversal x
  left_inv x := by
    change -reversal (-reversal x) = x
    rw [map_neg, reversal_twice, neg_neg]
  right_inv x := by
    change -reversal (-reversal x) = x
    rw [map_neg, reversal_twice, neg_neg]
  map_add' x y := by
    change -reversal (x + y) = -reversal x + -reversal y
    rw [map_add, neg_add]

theorem opposition_apply (x : Character (Fin 5)) : opposition x = -reversal x := rfl

theorem opposition_twice (x : Character (Fin 5)) : opposition (opposition x) = x :=
  opposition.left_inv x

theorem opposition_discriminant (x : Character (Fin 5)) :
    discriminant (opposition x) = -discriminant x := by
  rw [opposition_apply, map_neg, reversal_discriminant]

theorem opposition_root (i j : Fin 5) :
    opposition (root (Fin 5) i j) = root (Fin 5) j.rev i.rev := by
  rw [opposition_apply, reversal_root]
  simp only [root, map_sub, neg_sub]

theorem opposition_simple (i : Fin 4) :
    opposition (root (Fin 5) i.castSucc i.succ) =
      root (Fin 5) i.rev.castSucc i.rev.succ := by
  rw [opposition_root, Fin.rev_succ, Fin.rev_castSucc]

theorem opposition_positive (i j : Fin 5) (hij : i < j) :
    ∃ a b : Fin 5, a < b ∧ opposition (root (Fin 5) i j) = root (Fin 5) a b :=
  ⟨j.rev, i.rev, Fin.rev_lt_rev.mpr hij, opposition_root i j⟩

theorem opposition_form (x y : Character (Fin 5)) :
    form (opposition x) (opposition y) = form x y := by
  rw [opposition_apply, opposition_apply]
  simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]
  exact reversal_form x y

end Feit.TypeA4LatticeOppositionR20
