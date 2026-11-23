import Feit.PermutationSquareCycleGeometryR6
import Mathlib.Logic.Equiv.Fin.Basic

/-! Each actual minimal permutation orbit occurs exactly k times in a
cycle whose length is k times its minimal period. This supplies the literal
eigenvalue multiplicities of the original source torus profiles. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteCycleRepeatedSumR8
open Function

variable {X : Type*} [Fintype X] (v : Equiv.Perm X) (x : X)

def cycleMap : Fin (minimalPeriod v x) → {y : X // v.SameCycle x y} :=
  fun j => ⟨v^[j.val] x, ⟨(j.val : ℤ), by rw [zpow_natCast]; rfl⟩⟩

theorem cycleMap_injective : Function.Injective (cycleMap v x) := by
  intro i j h
  apply Fin.ext
  exact iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val h)

def cycleEquiv : Fin (minimalPeriod v x) ≃ {y : X // v.SameCycle x y} :=
  Equiv.ofBijective (cycleMap v x)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨cycleMap_injective v x, by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
        exact (PermutationSquareCycleGeometryR6.cycle_card v x).symm⟩)

theorem sum_minimal (f : X → ℕ) :
    (∑ j : Fin (minimalPeriod v x), f (v^[j.val] x)) =
      ∑ y : {y : X // v.SameCycle x y}, f y.val :=
  Fintype.sum_equiv (cycleEquiv v x) _ _ (fun _ => rfl)

theorem sum_repeated (k : ℕ) (f : X → ℕ) :
    (∑ j : Fin (minimalPeriod v x * k), f (v^[j.val] x)) =
      k * ∑ y : {y : X // v.SameCycle x y}, f y.val := by
  rw [Nat.mul_comm (minimalPeriod v x) k]
  have hh (i : Fin k) (j : Fin (minimalPeriod v x)) :
      v^[j.val + minimalPeriod v x * i.val] x = v^[j.val] x := by
    rw [← iterate_mod_minimalPeriod_eq]
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  calc
    _ = ∑ z : Fin k × Fin (minimalPeriod v x),
        f (v^[(finProdFinEquiv z).val] x) :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = k * ∑ j : Fin (minimalPeriod v x), f (v^[j.val] x) := by
      rw [Fintype.sum_prod_type]
      change (∑ i : Fin k, ∑ j : Fin (minimalPeriod v x),
        f (v^[j.val + minimalPeriod v x * i.val] x)) = _
      simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    _ = _ := by rw [sum_minimal]

end Feit.FiniteCycleRepeatedSumR8
