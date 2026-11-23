import Feit.TypeADiagonalFrobeniusR8
import Feit.TypeA4LatticeRationalFormR20

/-! A coordinate transposition on the original A4 character quotient is
the reflection in the corresponding literal root. The permutation action
is the existing descended character pullback; no new coordinate action or
finite-group attachment is introduced. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4LatticeTranspositionR20
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8
open TypeA4LatticeRationalFormR20

theorem pullback_swap (i j : Fin 5) (x : Character (Fin 5)) :
    characterPullback (Fin 5) (Equiv.swap i j) 1 x =
      x - pairing (Fin 5) x (coroot (Fin 5) i j) • root (Fin 5) i j := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  change characterPullback (Fin 5) (Equiv.swap i j) 1 (classOf (Fin 5) a) =
    classOf (Fin 5) a - pairing (Fin 5) (classOf (Fin 5) a)
      (coroot (Fin 5) i j) • root (Fin 5) i j
  rw [characterPullback_class, pairing_coroot]
  simp only [one_mul]
  have ha : (fun k => a (Equiv.swap i j k)) =
      a - (a i - a j) • (Pi.single i 1 - Pi.single j 1) := by
    funext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [Equiv.swap_apply_def, Pi.single_apply, Pi.sub_apply,
        Pi.smul_apply, zsmul_eq_mul] <;> ring
  rw [ha, map_sub, map_zsmul]
  rfl

theorem pullback_swap_twice (i j : Fin 5) (x : Character (Fin 5)) :
    characterPullback (Fin 5) (Equiv.swap i j) 1
      (characterPullback (Fin 5) (Equiv.swap i j) 1 x) = x := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  change characterPullback (Fin 5) (Equiv.swap i j) 1
    (characterPullback (Fin 5) (Equiv.swap i j) 1 (classOf (Fin 5) a)) =
      classOf (Fin 5) a
  simp only [characterPullback_class, one_mul, Equiv.swap_apply_self]

def transposition (i j : Fin 5) : Character (Fin 5) ≃+ Character (Fin 5) where
  toFun := characterPullback (Fin 5) (Equiv.swap i j) 1
  invFun := characterPullback (Fin 5) (Equiv.swap i j) 1
  left_inv := pullback_swap_twice i j
  right_inv := pullback_swap_twice i j
  map_add' := map_add (characterPullback (Fin 5) (Equiv.swap i j) 1)

theorem transposition_apply (i j : Fin 5) (x : Character (Fin 5)) :
    transposition i j x =
      x - pairing (Fin 5) x (coroot (Fin 5) i j) • root (Fin 5) i j :=
  pullback_swap i j x

theorem transposition_twice (i j : Fin 5) (x : Character (Fin 5)) :
    transposition i j (transposition i j x) = x :=
  pullback_swap_twice i j x

theorem transposition_classOf (i j : Fin 5) (a : Fin 5 → ℤ) :
    transposition i j (classOf (Fin 5) a) =
      classOf (Fin 5) (fun k => a (Equiv.swap i j k)) := by
  change classOf (Fin 5) (fun k => 1 * a (Equiv.swap i j k)) = _
  simp only [one_mul]

theorem form_root_pairing (x : Character (Fin 5)) (i j : Fin 5) :
    form x (root (Fin 5) i j) = (pairing (Fin 5) x (coroot (Fin 5) i j) : ℚ) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  change form (classOf (Fin 5) a) (root (Fin 5) i j) =
    (pairing (Fin 5) (classOf (Fin 5) a) (coroot (Fin 5) i j) : ℚ)
  rw [root, form_classOf, pairing_coroot]
  simp [Pi.sub_apply, Pi.single_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem root_norm_two (i j : Fin 5) (hij : i ≠ j) :
    form (root (Fin 5) i j) (root (Fin 5) i j) = 2 := by
  rw [form_root_pairing, pairing_root_self (Fin 5) i j hij]
  norm_num

theorem transposition_form (i j : Fin 5) (x y : Character (Fin 5)) :
    form (transposition i j x) (transposition i j y) = form x y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range y
  change form (transposition i j (classOf (Fin 5) a))
    (transposition i j (classOf (Fin 5) b)) =
      form (classOf (Fin 5) a) (classOf (Fin 5) b)
  rw [transposition_classOf, transposition_classOf, form_classOf, form_classOf]
  have hs (f : Fin 5 → ℚ) :
      (∑ k, f (Equiv.swap i j k)) = ∑ k, f k := Equiv.sum_comp (Equiv.swap i j) f
  rw [hs (fun k => (a k : ℚ) * (b k : ℚ)),
    hs (fun k => (a k : ℚ)), hs (fun k => (b k : ℚ))]

end Feit.TypeA4LatticeTranspositionR20
