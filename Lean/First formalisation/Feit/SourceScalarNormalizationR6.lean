import Feit.SourceUniformEigenvalueProductR6

/-! Realize the source's exponential normalization in the original algebraic
finite-field units through the same whole-unit psi. The ratio of two solutions
is an actual degree-one scalar. No choice of a new root convention, determinant
character, character value or packet equality is assumed. -/

noncomputable section
namespace Feit.SourceScalarNormalizationR6
open ScalarRootJoinCongruenceR3 SourceFiniteFieldConventionR5
open FiniteTorusCharacterFourierR3 OrdinaryUniformRootCosetR6

variable (k N : ℕ) [NeZero k] [NeZero N] (ε b : ℤ)

theorem chosenRoot_pow_order : chosenRoot k N ε b ^ (k * N) = 1 := by
  rw [chosenRoot, ← zpow_natCast, zpow_comm, zpow_natCast,
    (primitiveUnit_primitive (Nat.mul_pos (NeZero.pos k) (NeZero.pos N))).pow_eq_one,
    one_zpow]

theorem chosenRoot_source_power (hε : ε = 1 ∨ ε = -1) :
    chosenRoot k N ε b ^ (ε * (N : ℤ)) = primitiveUnit k ^ b := by
  have hr : primitiveUnit (k * N) ^ N = primitiveUnit k := by
    rw [Nat.mul_comm]
    exact SourceUniformEigenvalueProductR6.primitiveUnit_mul_pow N k
  have he : ε * b * (ε * (N : ℤ)) = (N : ℤ) * b := by
    rcases hε with rfl | rfl <;> ring
  rw [chosenRoot, ← zpow_mul, he, zpow_mul, zpow_natCast, hr]

variable (L : Type*) [Field L] (p : ℕ) (ψ : Convention L p)

theorem exists_normalized (hkp : k.Coprime p) (hNp : N.Coprime p) :
    ∃ lam0 : Lˣ, (ψ lam0).val = chosenRoot k N ε b := by
  let z : PrimeToRootConventionR4.primeToRoots p ℂˣ :=
    ⟨chosenRoot k N ε b, ⟨k * N,
      Nat.mul_pos (NeZero.pos k) (NeZero.pos N), hkp.mul_left hNp,
      chosenRoot_pow_order k N ε b⟩⟩
  exact ⟨ψ.symm z, congrArg Subtype.val (ψ.apply_symm_apply z)⟩

variable (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)

include hφ in
theorem exists_normalized_fixed_scalar (hkp : k.Coprime p) (hNp : N.Coprime p)
    (hε : ε = 1 ∨ ε = -1) (hQN : Q - 1 = ε * (N : ℤ))
    (lam : Lˣ) (hlam : (ψ lam).val ^ (Q - 1) = primitiveUnit k ^ b) :
    ∃ c : fixedTorus φ 1, (ψ (c.val * lam)).val = chosenRoot k N ε b := by
  obtain ⟨lam0, h0⟩ := exists_normalized k N ε b L p ψ hkp hNp
  have hpow : (lam0 / lam) ^ (Q - 1) = 1 := by
    apply ψ.injective
    apply Subtype.ext
    simp only [map_zpow, map_div, map_one, Subgroup.coe_zpow,
      Subgroup.coe_div, Subgroup.coe_one, div_zpow, h0]
    rw [hlam, hQN, chosenRoot_source_power k N ε b hε, div_self']
  have hf : φ (lam0 / lam) = lam0 / lam := by
    rw [hφ]
    calc
      (lam0 / lam) ^ Q = (lam0 / lam) ^ (Q - 1) * (lam0 / lam) := by
        rw [zpow_sub, zpow_one]
        group
      _ = lam0 / lam := by rw [hpow, one_mul]
  let c : fixedTorus φ 1 := ⟨lam0 / lam, by
    change φ^[1] (lam0 / lam) = lam0 / lam
    simpa only [Function.iterate_one] using hf⟩
  refine ⟨c, ?_⟩
  change (ψ ((lam0 / lam) * lam)).val = _
  simpa only [div_mul_cancel] using h0

theorem stable_fixed_scalar_mul (lam : Lˣ) (hstable : Stable φ k lam)
    (c : fixedTorus φ 1) : Stable φ k (c.val * lam) := by
  apply (stable_iff φ k (c.val * lam)).mpr
  have hc : φ c.val = c.val := by
    have hc : φ^[1] c.val = c.val := c.property
    simpa only [Function.iterate_one] using hc
  have he : (c.val * lam)⁻¹ * φ (c.val * lam) = lam⁻¹ * φ lam := by
    rw [map_mul, hc]
    group
  rw [he]
  exact (stable_iff φ k lam).mp hstable

end Feit.SourceScalarNormalizationR6
