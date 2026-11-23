import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-! Explicit scalar Lang solvability by taking genuine roots in an
algebraically closed field. The split and inverse-Frobenius maps are computed
as positive and negative powers. In prime characteristic the Frobenius maps
are actual multiplicative automorphisms. No algebraic connectedness or Lang
surjectivity theorem is an input. -/

noncomputable section
namespace Feit.AlgClosedScalarLangR3

variable (K : Type*) [Field K] [IsAlgClosed K]

theorem units_pow_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun x : Kˣ => x ^ n) := by
  intro u
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) hn
  have hne : z ≠ 0 := by
    intro he
    apply u.ne_zero
    simpa only [he, zero_pow hn.ne'] using hz.symm
  exact ⟨Units.mk0 z hne, Units.ext hz⟩

omit [IsAlgClosed K] in
theorem linearLang_eq_power (q : ℕ) (hq : 0 < q) (x : Kˣ) :
    x⁻¹ * x ^ q = x ^ (q - 1) := by
  rw [← mul_pow_sub_one hq.ne' x, ← mul_assoc, inv_mul_cancel, one_mul]

omit [IsAlgClosed K] in
theorem unitaryLang_eq_inverse_power (q : ℕ) (x : Kˣ) :
    x⁻¹ * (x ^ q)⁻¹ = (x ^ (q + 1))⁻¹ := by
  rw [pow_succ, mul_inv_rev]

omit [IsAlgClosed K] in
theorem unitaryLang_eq_zpower (q : ℕ) (x : Kˣ) :
    x⁻¹ * (x ^ q)⁻¹ = x ^ (-((q + 1 : ℕ) : ℤ)) := by
  rw [unitaryLang_eq_inverse_power]
  simp only [zpow_neg, zpow_natCast]

theorem linearLang_surjective (q : ℕ) (hq : 2 ≤ q) :
    Function.Surjective (fun x : Kˣ => x⁻¹ * x ^ q) := by
  intro u
  obtain ⟨x, hx⟩ := units_pow_surjective K (q - 1) (by omega) u
  exact ⟨x, (linearLang_eq_power K q (by omega) x).trans hx⟩

theorem unitaryLang_surjective (q : ℕ) :
    Function.Surjective (fun x : Kˣ => x⁻¹ * (x ^ q)⁻¹) := by
  intro u
  obtain ⟨x, hx⟩ := units_pow_surjective K (q + 1) (by omega) u⁻¹
  refine ⟨x, ?_⟩
  dsimp only at hx ⊢
  rw [unitaryLang_eq_inverse_power, hx, inv_inv]

/-- Componentwise split solvability, for any genuine index type. -/
theorem linearTupleLang_surjective (S : Type*) (q : ℕ) (hq : 2 ≤ q) :
    Function.Surjective (fun x : S → Kˣ => x⁻¹ * x ^ q) := by
  classical
  intro u
  choose x hx using fun s => linearLang_surjective K q hq (u s)
  exact ⟨x, funext hx⟩

/-- Componentwise inverse-Frobenius solvability. -/
theorem unitaryTupleLang_surjective (S : Type*) (q : ℕ) :
    Function.Surjective (fun x : S → Kˣ => x⁻¹ * (x ^ q)⁻¹) := by
  classical
  intro u
  choose x hx using fun s => unitaryLang_surjective K q (u s)
  exact ⟨x, funext hx⟩

section Frobenius
variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The actual iterated field Frobenius, restricted to field units. -/
def unitFrobenius (f : ℕ) : Kˣ ≃* Kˣ :=
  Units.mapEquiv (iterateFrobeniusEquiv K p f).toMulEquiv

@[simp] theorem unitFrobenius_apply (f : ℕ) (x : Kˣ) :
    unitFrobenius K p f x = x ^ (p ^ f) := by
  apply Units.ext
  rfl

/-- Inversion after field Frobenius is an actual automorphism of the scalar
unit group. It is not asserted to be a field automorphism. -/
def inverseUnitFrobenius (f : ℕ) : Kˣ ≃* Kˣ :=
  (unitFrobenius K p f).trans (MulEquiv.inv Kˣ)

@[simp] theorem inverseUnitFrobenius_apply (f : ℕ) (x : Kˣ) :
    inverseUnitFrobenius K p f x = (x ^ (p ^ f))⁻¹ := by
  change (unitFrobenius K p f x)⁻¹ = _
  rw [unitFrobenius_apply]

theorem unitFrobenius_lang_surjective (f : ℕ) (hf : 0 < f) :
    Function.Surjective (fun x : Kˣ => x⁻¹ * unitFrobenius K p f x) := by
  simp only [unitFrobenius_apply]
  apply linearLang_surjective
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp.trans (Nat.le_self_pow hf.ne' p)

theorem inverseUnitFrobenius_lang_surjective (f : ℕ) :
    Function.Surjective (fun x : Kˣ => x⁻¹ * inverseUnitFrobenius K p f x) := by
  simp only [inverseUnitFrobenius_apply]
  exact unitaryLang_surjective K (p ^ f)

end Frobenius
end Feit.AlgClosedScalarLangR3
