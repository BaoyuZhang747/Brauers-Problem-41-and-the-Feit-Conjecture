import Feit.TypeA4LatticeRationalFormR20
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The sharp lower bound for the actual centered A4 form at any integral
coordinate representative. Equality is characterized before choosing a
representative whose coordinate sum lies between zero and four. -/

noncomputable section
open scoped BigOperators
namespace Feit.TypeA4LatticeCoordinateMinimumR20
open TypeADiagonalLatticesR8 TypeA4LatticeRationalFormR20

theorem sum_le_sum_sq (a : Fin 5 → ℤ) :
    ∑ i, a i ≤ ∑ i, (a i) ^ 2 :=
  Finset.sum_le_sum fun i _ => Int.le_self_sq (a i)

theorem sum_eq_sum_sq_iff (a : Fin 5 → ℤ) :
    (∑ i, a i) = (∑ i, (a i) ^ 2) ↔ ∀ i, a i = 0 ∨ a i = 1 := by
  constructor
  · intro h i
    have hcoord : ∀ j ∈ (Finset.univ : Finset (Fin 5)), a j = (a j) ^ 2 :=
      (Finset.sum_eq_sum_iff_of_le
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => Int.le_self_sq (a j))).mp h
    exact eq_zero_or_one_of_sq_eq_self (hcoord i (Finset.mem_univ i)).symm
  · intro h
    apply Finset.sum_congr rfl
    intro i _
    rcases h i with hi | hi <;> simp [hi]

theorem form_lower_bound (a : Fin 5 → ℤ) :
    let r : ℚ := ∑ i, (a i : ℚ)
    r * (5 - r) / 5 ≤ form (classOf (Fin 5) a) (classOf (Fin 5) a) := by
  dsimp only
  have hsum : (∑ i, (a i : ℚ)) ≤ ∑ i, (a i : ℚ) ^ 2 := by
    exact_mod_cast sum_le_sum_sq a
  rw [form_classOf]
  simp only [pow_two] at hsum
  nlinarith

theorem form_lower_bound_eq_iff (a : Fin 5 → ℤ) :
    (let r : ℚ := ∑ i, (a i : ℚ);
      form (classOf (Fin 5) a) (classOf (Fin 5) a) = r * (5 - r) / 5) ↔
        ∀ i, a i = 0 ∨ a i = 1 := by
  dsimp only
  rw [form_classOf]
  have heq : ((∑ i, (a i : ℚ)) = ∑ i, (a i : ℚ) ^ 2) ↔
      ∀ i, a i = 0 ∨ a i = 1 := by
    constructor
    · intro h
      apply (sum_eq_sum_sq_iff a).mp
      exact_mod_cast h
    · intro h
      have hi := (sum_eq_sum_sq_iff a).mpr h
      exact_mod_cast hi
  rw [← heq]
  simp only [pow_two]
  constructor <;> intro h <;> nlinarith

end Feit.TypeA4LatticeCoordinateMinimumR20
