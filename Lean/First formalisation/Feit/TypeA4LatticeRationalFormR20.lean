import Feit.TypeA4LatticeDiscriminantR20

/-! The actual centered-coordinate rational form on the existing A4 weight
lattice. Both the coordinate realization and the form descend through the
literal constant-vector quotient. No Euclidean E8 recognition is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4LatticeRationalFormR20
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20

def rawCenter : (Fin 5 → ℤ) →+ (Fin 5 → ℚ) where
  toFun a i := (a i : ℚ) - (∑ j, (a j : ℚ)) / 5
  map_zero' := by ext i; simp
  map_add' a b := by
    ext i
    simp only [Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, add_div]
    ring

theorem rawCenter_constant (c : ℤ) :
    rawCenter (constant (Fin 5) c) = 0 := by
  ext i
  change (c : ℚ) - (∑ _ : Fin 5, (c : ℚ)) / 5 = 0
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def center : Character (Fin 5) →+ (Fin 5 → ℚ) :=
  QuotientAddGroup.lift _ rawCenter (by
    rintro _ ⟨c, rfl⟩
    exact rawCenter_constant c)

theorem center_classOf (a : Fin 5 → ℤ) (i : Fin 5) :
    center (classOf (Fin 5) a) i = (a i : ℚ) - (∑ j, (a j : ℚ)) / 5 := rfl

theorem center_sum_zero (x : Character (Fin 5)) :
    ∑ i, center x i = 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  change (∑ i, ((a i : ℚ) - (∑ j, (a j : ℚ)) / 5)) = 0
  simp only [Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem center_rootInclusion (y : Cocharacter (Fin 5)) (i : Fin 5) :
    center (rootInclusion y) i = (y.val i : ℚ) := by
  have hy : ∑ j, y.val j = 0 := y.property
  have hq : ∑ j, (y.val j : ℚ) = 0 := by exact_mod_cast hy
  change (y.val i : ℚ) - (∑ j, (y.val j : ℚ)) / 5 = (y.val i : ℚ)
  rw [hq, zero_div, sub_zero]

theorem center_injective : Function.Injective center := by
  apply (injective_iff_map_eq_zero center).mpr
  intro x hx
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  have hz (i : Fin 5) : (a i : ℚ) = (∑ j, (a j : ℚ)) / 5 := by
    have hi := congrFun hx i
    change (a i : ℚ) - (∑ j, (a j : ℚ)) / 5 = 0 at hi
    exact sub_eq_zero.mp hi
  have ha : a = constant (Fin 5) (a 0) := by
    funext i
    exact Int.cast_injective ((hz i).trans (hz 0).symm)
  rw [ha]
  exact classOf_constant (a 0)

def dot (a : Fin 5 → ℚ) : (Fin 5 → ℚ) →+ ℚ where
  toFun b := ∑ i, a i * b i
  map_zero' := by simp
  map_add' b c := by simp [mul_add, Finset.sum_add_distrib]

def form : Character (Fin 5) →+ Character (Fin 5) →+ ℚ where
  toFun x := (dot (center x)).comp center
  map_zero' := by ext y; simp [dot]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    change (∑ i, center (x + y) i * center z i) =
      (∑ i, center x i * center z i) + ∑ i, center y i * center z i
    rw [map_add]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem form_eq_dot (x y : Character (Fin 5)) :
    form x y = ∑ i, center x i * center y i := rfl

theorem form_symmetric (x y : Character (Fin 5)) : form x y = form y x := by
  simp only [form_eq_dot, mul_comm]

theorem form_classOf (a b : Fin 5 → ℤ) :
    form (classOf (Fin 5) a) (classOf (Fin 5) b) =
      (∑ i, (a i : ℚ) * (b i : ℚ)) -
        (∑ i, (a i : ℚ)) * (∑ i, (b i : ℚ)) / 5 := by
  simp only [form_eq_dot, center_classOf, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem form_rootInclusion (y z : Cocharacter (Fin 5)) :
    form (rootInclusion y) (rootInclusion z) =
      ∑ i, (y.val i : ℚ) * (z.val i : ℚ) := by
  simp only [form_eq_dot, center_rootInclusion]

theorem form_nonneg (x : Character (Fin 5)) : 0 ≤ form x x := by
  rw [form_eq_dot]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (center x i)

end Feit.TypeA4LatticeRationalFormR20
