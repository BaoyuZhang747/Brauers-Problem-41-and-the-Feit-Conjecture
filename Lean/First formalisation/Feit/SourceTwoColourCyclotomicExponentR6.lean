import Feit.SourceScalarCyclotomicExponentR6
import Feit.SourcePacketPrescribedExponentR6

/-! The original two-colour scalar and the manuscript's prescribed exponent,
for an actual automorphism of cyclotomicClosure. The prescribed action is
required only on the literal original psi(lambda). No determinant-normalized
lambda, action on a larger common-order field, complex-automorphism extension,
or character-packet equality is assumed. The purely scalar coset criterion
is reused from the already proved original-lambda congruence. -/

noncomputable section
namespace Feit.SourceTwoColourCyclotomicExponentR6
open SourceScalarCyclotomicExponentR6 CyclotomicClosureFiniteRootActionR6
open FiniteTorusCharacterFourierR3 OrdinaryUniformRootCosetR6
open FiniteSourceTwoColourTorusR6 ScalarCosetStabilizerR3 ScalarRootJoinCongruenceR3

abbrev sourceExponent (L : Type*) [Field L] (Q : ℤ) (hQ : (Q : L) = 0)
    (k a b : ℕ) (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : ℕ :=
  exponent (Q ^ (rank k a b).factorial - 1).natAbs
    (SourceScalarTorusConventionR4.order_pos L Q hQ _ (Nat.factorial_pos _)) τ

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (hstable : Stable φ k lam) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
  (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ)
  (hu : (τ (psiValue L p ψ lam) : ℂ) = ((ψ lam).val : ℂ) ^ u)

include F hφ hstable h2kp ha hb hu in
theorem support_power_eq :
    lam ^ sourceExponent L Q hQ k a b τ = lam ^ u := by
  let x := toTorus φ (2 * k) lam (largeStable φ k lam hstable) F p ψ h2kp
    (rank k a b) (two_k_le_rank k ha hb) ⟨lam, self_mem_support _ _⟩
  exact point_power_eq_of_psi_action L p ψ φ Q hφ hQ
    (rank k a b).factorial (Nat.factorial_pos _) τ x u hu

variable (t : ℤ) (hlam : (ψ lam).val ^ (Q - 1) = primitiveUnit k ^ t)

include F hφ hstable h2kp ha hb hu hlam in
theorem coset_translate_iff_prescribed :
    (∃ c : fixedTorus φ 1,
      coset k (c.val * lam) = coset k (lam ^ sourceExponent L Q hQ k a b τ)) ↔
      (Nat.gcd k (Q - 1).natAbs : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [support_power_eq F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb τ u hu]
  exact SourcePacketPrescribedExponentR6.coset_translate_power_iff
    F L p ψ φ Q hφ hQ k h2kp lam u t hlam

include F hφ hstable h2kp ha hb hu hlam in
theorem coset_translate_iff_reduced :
    (∃ c : fixedTorus φ 1,
      coset k (c.val * lam) = coset k (lam ^ sourceExponent L Q hQ k a b τ)) ↔
      ((Nat.gcd k (Q - 1).natAbs /
        Nat.gcd (Nat.gcd k (Q - 1).natAbs) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  rw [coset_translate_iff_prescribed F L p ψ φ Q hφ hQ k h2kp lam hstable
    a b ha hb τ u hu t hlam]
  exact reduced_gcd_dvd_iff
    (Nat.gcd_pos_of_pos_left (Q - 1).natAbs (NeZero.pos k)) t ((u : ℤ) - 1)

end Feit.SourceTwoColourCyclotomicExponentR6
