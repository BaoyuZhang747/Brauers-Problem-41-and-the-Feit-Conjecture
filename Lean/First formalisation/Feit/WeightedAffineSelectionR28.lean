import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! The finite selection step in manuscript Corollary 4.13.
An actual affine permutation family preserving weights of coprime total
fixes their weighted affine average. The coefficient index needs no group
structure. Attaching these weights to the original extension torsor and
cohomological multiplicities is a separate manuscript obligation. -/
noncomputable section
namespace Feit.WeightedAffineSelectionR28
open scoped BigOperators

/-- Reindex the literal weighted coordinate sum by one affine permutation. -/
theorem weighted_sum_affine
    {X : Type*} [Fintype X] {n : ℕ} [NeZero n]
    (e : X ≃ ZMod n) (w : X → ℕ) (a : Equiv.Perm X)
    (u b : ZMod n)
    (ha : ∀ x, e (a x) = u * e x + b)
    (hw : ∀ x, w (a x) = w x) :
    (∑ x, (w x : ZMod n) * e x) =
      u * (∑ x, (w x : ZMod n) * e x) + b * (∑ x, (w x : ZMod n)) := by
  classical
  calc
    (∑ x, (w x : ZMod n) * e x) =
        ∑ x, (w (a x) : ZMod n) * e (a x) := (Equiv.sum_comp a (fun x => (w x : ZMod n) * e x)).symm
    _ = ∑ x, (w x : ZMod n) * (u * e x + b) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hw, ha]
    _ = u * (∑ x, (w x : ZMod n) * e x) + b * (∑ x, (w x : ZMod n)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro x _
        ring
      · apply Finset.sum_congr rfl
        intro x _
        ring

/-- The same explicitly constructed point is fixed by the entire family.
It need not belong to the positive-weight support. -/
theorem exists_fixed_of_coprime_weight
    {X Γ : Type*} [Fintype X] {n : ℕ} [NeZero n]
    (e : X ≃ ZMod n) (w : X → ℕ)
    (a : Γ → Equiv.Perm X) (u b : Γ → ZMod n)
    (ha : ∀ γ x, e (a γ x) = u γ * e x + b γ)
    (hw : ∀ γ x, w (a γ x) = w x)
    (hcop : (∑ x, w x).Coprime n) :
    ∃ x : X, ∀ γ, a γ x = x := by
  classical
  let m : ℕ := ∑ x, w x
  let S : ZMod n := ∑ x, (w x : ZMod n) * e x
  let k : ZMod n := (m : ZMod n)⁻¹
  have hm : (m : ZMod n) * k = 1 := ZMod.coe_mul_inv_eq_one m hcop
  refine ⟨e.symm (k * S), ?_⟩
  intro γ
  have hs : S = u γ * S + b γ * (m : ZMod n) := by
    simpa only [S, m, Nat.cast_sum] using weighted_sum_affine e w (a γ) (u γ) (b γ)
      (ha γ) (hw γ)
  apply e.injective
  simp only [ha, Equiv.apply_symm_apply]
  calc
    u γ * (k * S) + b γ = u γ * (k * S) + b γ * ((m : ZMod n) * k) := by
      rw [hm, mul_one]
    _ = k * (u γ * S + b γ * (m : ZMod n)) := by ring
    _ = k * S := by rw [← hs]

/-- Prime-to-p multiplicity suffices for any p-power cyclic torsor,
including the trivial quotient when the exponent is zero. -/
theorem exists_fixed_of_prime_power_weight
    {X Γ : Type*} [Fintype X] (p k : ℕ) (hp : p.Prime)
    (e : X ≃ ZMod (p ^ k)) (w : X → ℕ)
    (a : Γ → Equiv.Perm X) (u b : Γ → ZMod (p ^ k))
    (ha : ∀ γ x, e (a γ x) = u γ * e x + b γ)
    (hw : ∀ γ x, w (a γ x) = w x)
    (hm : ¬ p ∣ ∑ x, w x) : ∃ x : X, ∀ γ, a γ x = x := by
  letI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc : (∑ x, w x).Coprime p := (hp.coprime_iff_not_dvd.mpr hm).symm
  exact exists_fixed_of_coprime_weight e w a u b ha hw (Nat.Coprime.pow_right k hc)

end Feit.WeightedAffineSelectionR28
