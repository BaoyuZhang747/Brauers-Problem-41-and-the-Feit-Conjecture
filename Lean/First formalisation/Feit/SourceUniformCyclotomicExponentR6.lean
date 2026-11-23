import Feit.SourceScalarCyclotomicExponentR6
import Feit.OrdinaryUniformTorusLabelR6
import Feit.FiniteSourceOriginalCosetCongruenceR6

/-! Prescribed cyclotomic-closure exponents on the original uniform scalar.
Only k coprime to the characteristic is needed; characteristic two remains
allowed. The original psi(lambda) and its signed Frobenius-power equation
are unchanged. These are scalar/coset criteria; actual character-packet
transport and any fixed-field application are separate proved consumers. -/

noncomputable section
namespace Feit.SourceUniformCyclotomicExponentR6
open SourceScalarCyclotomicExponentR6 CyclotomicClosureFiniteRootActionR6
open FiniteTorusCharacterFourierR3 OrdinaryUniformRootCosetR6
open OrdinaryUniformTorusLabelR6 ScalarCosetStabilizerR3 ScalarRootJoinCongruenceR3
open FiniteSourceOriginalCosetCongruenceR6

abbrev sourceExponent (L : Type*) [Field L] (Q : ℤ) (hQ : (Q : L) = 0)
    (k a : ℕ) (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : ℕ :=
  exponent (Q ^ (rank k a).factorial - 1).natAbs
    (SourceScalarTorusConventionR4.order_pos L Q hQ _ (Nat.factorial_pos _)) τ

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)

include F hφ hQ hkp in
theorem coset_translate_power_iff (u : ℕ) (t : ℤ)
    (hlam : (ψ lam).val ^ (Q - 1) = primitiveUnit k ^ t) :
    (∃ c : fixedTorus φ 1, coset k (c.val * lam) = coset k (lam ^ u)) ↔
      (Nat.gcd k (Q - 1).natAbs : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [translate_exists_iff (rootsOfUnity k L) (fixedTorus φ 1),
    ScalarTorusCardinalityR3.fixedTorus_eq_rootsOfUnity L φ Q hφ 1]
  simp only [pow_one]
  have he : lam⁻¹ * lam ^ u = lam ^ ((u : ℤ) - 1) := by
    rw [zpow_sub, zpow_natCast, zpow_one]
    exact mul_comm _ _
  rw [he]
  apply source_signed_original_mem_join_iff F L p ψ k (Q - 1) (NeZero.pos k)
  · simpa only [pow_one] using
      SourceScalarTorusConventionR4.denominator_ne_zero L Q hQ 1 Nat.one_pos
  · exact hkp
  · simpa only [pow_one] using
      SourceScalarTorusConventionR4.order_coprime L p Q hQ 1 Nat.one_pos
  · exact hlam

variable (hstable : Stable φ k lam) (a : ℕ) (ha : 0 < a)
  (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ)
  (hu : (τ (psiValue L p ψ lam) : ℂ) = ((ψ lam).val : ℂ) ^ u)

include F hφ hstable hkp ha hu in
theorem support_power_eq :
    lam ^ sourceExponent L Q hQ k a τ = lam ^ u := by
  let x := toTorus φ k lam hstable F p ψ hkp
    (rank k a) (k_le_rank k ha) ⟨lam, self_mem_support _ _⟩
  exact point_power_eq_of_psi_action L p ψ φ Q hφ hQ
    (rank k a).factorial (Nat.factorial_pos _) τ x u hu

variable (t : ℤ) (hlam : (ψ lam).val ^ (Q - 1) = primitiveUnit k ^ t)

include F hφ hstable hkp ha hu hlam in
theorem coset_translate_iff_prescribed :
    (∃ c : fixedTorus φ 1,
      coset k (c.val * lam) = coset k (lam ^ sourceExponent L Q hQ k a τ)) ↔
      (Nat.gcd k (Q - 1).natAbs : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [support_power_eq F L p ψ φ Q hφ hQ k hkp lam hstable a ha τ u hu]
  exact coset_translate_power_iff F L p ψ φ Q hφ hQ k hkp lam u t hlam

include F hφ hstable hkp ha hu hlam in
theorem coset_translate_iff_reduced :
    (∃ c : fixedTorus φ 1,
      coset k (c.val * lam) = coset k (lam ^ sourceExponent L Q hQ k a τ)) ↔
      ((Nat.gcd k (Q - 1).natAbs /
        Nat.gcd (Nat.gcd k (Q - 1).natAbs) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  rw [coset_translate_iff_prescribed F L p ψ φ Q hφ hQ k hkp lam hstable
    a ha τ u hu t hlam]
  exact reduced_gcd_dvd_iff
    (Nat.gcd_pos_of_pos_left (Q - 1).natAbs (NeZero.pos k)) t ((u : ℤ) - 1)

end Feit.SourceUniformCyclotomicExponentR6
