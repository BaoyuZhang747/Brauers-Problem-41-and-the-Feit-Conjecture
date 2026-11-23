import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient

/-! Actual prime-power unit groups used for the primary linear parts of
the two-prime affine action. The higher reduction kernel has its exact
prime-power cardinality, including the trivial bottom layer. -/

namespace Feit.PrimePowerUnitGroups

theorem dyadic (a : ℕ) : IsPGroup 2 (ZMod (2 ^ a))ˣ := by
  cases a with
  | zero =>
    apply IsPGroup.of_card (n := 0)
    norm_num [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  | succ a =>
    apply IsPGroup.of_card (n := a)
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp

theorem prime_reduction_kernel_card {p : ℕ} (hp : p.Prime) (b : ℕ) :
    Nat.card (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero b))).ker = p ^ b := by
  let : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero b))
  have hs : Function.Surjective f := ZMod.unitsMap_surjective _
  have hcbase : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hctop : Nat.card (ZMod (p ^ (b + 1)))ˣ = p ^ b * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ hp]
  have hc := f.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Nat.card_congr (Subgroup.topEquiv).toEquiv,
    hcbase, hctop] at hc
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hc

theorem prime_reduction_kernel {p : ℕ} (hp : p.Prime) (b : ℕ) :
    IsPGroup p (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero b))).ker :=
  IsPGroup.of_card (prime_reduction_kernel_card hp b)

theorem ternary_subgroup (b : ℕ) (U : Subgroup (ZMod (3 ^ (b + 1)))ˣ)
    (hU : ∀ u : U, ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero b)) u.val = 1) :
    IsPGroup 3 U := by
  apply (prime_reduction_kernel Nat.prime_three b).to_le
  intro u hu
  exact hU ⟨u, hu⟩

end Feit.PrimePowerUnitGroups
