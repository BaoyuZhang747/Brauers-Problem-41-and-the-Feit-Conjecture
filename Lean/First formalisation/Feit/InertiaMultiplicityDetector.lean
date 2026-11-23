import Feit.IntegralPermutationDetector
import Mathlib.Algebra.Torsor.Defs

/-!
# Odd multiplicity excludes a nontrivial inertia translation

This is the final finite-action step of `cla:integral-extension-detector`
and `exc:abelian-two-detector`. Multiplicities are literal integer (or natural)
weights on the finite torsor of modular extensions. Their translation stabilizer
is a subgroup, and odd total weight forces that subgroup to be trivial when
the acting line group is a 2-group. The fixed-odd-weight argument is reused
from `IntegralPermutationDetector`; no involution pairing is assumed.

The homomorphism and chosen-point endpoints preserve the same extension.
Construction of the modular torsor, the decomposition multiplicities and
the arithmetic interpretation of inertia remain separate inputs.
-/

noncomputable section
namespace Feit.InertiaMultiplicityDetector

open scoped BigOperators

variable {L X : Type*} [Group L] [MulAction L X]

/-- Actual translations that preserve every multiplicity. -/
def multiplicityStabilizer (w : X → ℤ) : Subgroup L where
  carrier := {l | ∀ x, w (l • x) = w x}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro l t hl ht x
    rw [mul_smul, hl, ht]
  inv_mem' := by
    intro l hl x
    have h := hl (l⁻¹ • x)
    simpa only [smul_inv_smul] using h.symm

@[simp] theorem mem_multiplicityStabilizer (w : X → ℤ) (l : L) :
    l ∈ multiplicityStabilizer w ↔ ∀ x, w (l • x) = w x := Iff.rfl

/-- Odd invariant total weight excludes every nonidentity translation in
a free action of a subgroup of a 2-group. Finiteness is required only of
the weighted set, so the result also covers any finite torsor. -/
theorem subgroup_eq_bot_of_odd_int_sum [Fintype X]
    (hL : IsPGroup 2 L) (H : Subgroup L) (w : X → ℤ)
    (hfree : ∀ (l : L) (x : X), l • x = x → l = 1)
    (hinv : ∀ l ∈ H, ∀ x, w (l • x) = w x)
    (hsum : Odd (∑ x, w x)) : H = ⊥ := by
  obtain ⟨x, hx, _⟩ := IntegralPermutationDetector.exists_fixed_odd_weight
    (hL.to_subgroup H) w (fun l x => hinv l.val l.property x) hsum
  apply le_antisymm _ bot_le
  intro l hl
  apply Subgroup.mem_bot.mpr
  exact hfree l x (hx ⟨l, hl⟩)

section Torsor

variable {T : Type*} [Torsor L T] [Fintype T]

/-- In a genuine finite torsor the freeness premise is discharged by
the torsor laws, without an assumed fixed-point-free pairing. -/
theorem torsor_subgroup_eq_bot_of_odd_int_sum
    (hL : IsPGroup 2 L) (H : Subgroup L) (w : T → ℤ)
    (hinv : ∀ l ∈ H, ∀ x, w (l • x) = w x)
    (hsum : Odd (∑ x, w x)) : H = ⊥ := by
  apply subgroup_eq_bot_of_odd_int_sum hL H w _ hinv hsum
  intro l x hx
  apply smul_right_cancel x
  simpa only [one_smul] using hx

theorem multiplicityStabilizer_eq_bot
    (hL : IsPGroup 2 L) (w : T → ℤ) (hsum : Odd (∑ x, w x)) :
    multiplicityStabilizer (L := L) w = ⊥ :=
  torsor_subgroup_eq_bot_of_odd_int_sum hL _ w (fun _ hl => hl) hsum

/-- Nonnegative multiplicities need no additional argument beyond their
integer images. -/
theorem torsor_subgroup_eq_bot_of_odd_nat_sum
    (hL : IsPGroup 2 L) (H : Subgroup L) (w : T → ℕ)
    (hinv : ∀ l ∈ H, ∀ x, w (l • x) = w x)
    (hsum : Odd (∑ x, w x)) : H = ⊥ := by
  apply torsor_subgroup_eq_bot_of_odd_int_sum hL H (fun x => (w x : ℤ))
  · intro l hl x
    rw [hinv l hl x]
  · simpa only [Nat.cast_sum] using (hsum.natCast (R := ℤ))

variable {I : Type*} [Group I]

/-- The actual image of the inertia-to-line homomorphism is trivial.
The inertia group itself need not be a 2-group. -/
theorem hom_range_eq_bot_of_odd_int_sum
    (hL : IsPGroup 2 L) (ν : I →* L) (w : T → ℤ)
    (hinv : ∀ σ x, w (ν σ • x) = w x)
    (hsum : Odd (∑ x, w x)) : ν.range = ⊥ := by
  apply torsor_subgroup_eq_bot_of_odd_int_sum hL ν.range w _ hsum
  rintro l ⟨σ, rfl⟩ x
  exact hinv σ x

theorem hom_apply_eq_one_of_odd_int_sum
    (hL : IsPGroup 2 L) (ν : I →* L) (w : T → ℤ)
    (hinv : ∀ σ x, w (ν σ • x) = w x)
    (hsum : Odd (∑ x, w x)) (σ : I) : ν σ = 1 := by
  have hmem : ν σ ∈ ν.range := ⟨σ, rfl⟩
  rw [hom_range_eq_bot_of_odd_int_sum hL ν w hinv hsum] at hmem
  exact Subgroup.mem_bot.mp hmem

theorem hom_eq_one_of_odd_int_sum
    (hL : IsPGroup 2 L) (ν : I →* L) (w : T → ℤ)
    (hinv : ∀ σ x, w (ν σ • x) = w x)
    (hsum : Odd (∑ x, w x)) : ν = 1 := by
  ext σ
  exact hom_apply_eq_one_of_odd_int_sum hL ν w hinv hsum σ

/-- Return to the original chosen extension, not merely some element of
its torsor. The return equation is supplied by the actual inertia twists. -/
theorem inertia_fixes_chosen_extension
    {Y : Type*} [MulAction I Y] [MulAction L Y]
    (hL : IsPGroup 2 L) (ν : I →* L) (w : T → ℤ)
    (hinv : ∀ σ x, w (ν σ • x) = w x)
    (hsum : Odd (∑ x, w x)) (y : Y)
    (hreturn : ∀ σ : I, σ • y = ν σ • y) : ∀ σ : I, σ • y = y := by
  intro σ
  rw [hreturn, hom_apply_eq_one_of_odd_int_sum hL ν w hinv hsum, one_smul]

end Torsor
end Feit.InertiaMultiplicityDetector
