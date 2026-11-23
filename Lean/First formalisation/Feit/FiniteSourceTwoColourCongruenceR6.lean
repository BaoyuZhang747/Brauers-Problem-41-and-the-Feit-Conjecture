import Feit.FiniteSourceTwoColourPowerR6
import Feit.FiniteSourceOriginalCosetCongruenceR6

/-! The original-lambda scalar-translate criterion reduces to the exact
source gcd congruence. Signed Frobenius Q-1 is retained in the source
equation; its positive absolute value is used only for the root subgroup. -/

noncomputable section
namespace Feit.FiniteSourceTwoColourCongruenceR6
open FiniteSourceTwoColourTorusR6 FiniteSourceTwoColourPowerR6
open FiniteSourceOriginalCosetCongruenceR6 OrdinaryUniformRootCosetR6
open ScalarCosetStabilizerR3 ScalarRootJoinCongruenceR3 FiniteTorusCharacterFourierR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) (t : ℤ)
  (hlam : (ψ lam).val ^ (Q - 1) = primitiveUnit k ^ t)

include h2kp hlam

theorem exists_scalar_coset_translate_iff :
    (∃ c : fixedTorus φ 1,
      coset k (c.val * lam) = coset k (lam ^ sourceExponent F p ψ φ Q hφ hQ k a b σ)) ↔
      (Nat.gcd k (Q - 1).natAbs : ℤ) ∣
        t * ((sourceExponent F p ψ φ Q hφ hQ k a b σ : ℤ) - 1) := by
  rw [translate_exists_iff (rootsOfUnity k L) (fixedTorus φ 1)]
  rw [ScalarTorusCardinalityR3.fixedTorus_eq_rootsOfUnity L φ Q hφ 1]
  simp only [pow_one]
  have he : lam⁻¹ * lam ^ sourceExponent F p ψ φ Q hφ hQ k a b σ =
      lam ^ ((sourceExponent F p ψ φ Q hφ hQ k a b σ : ℤ) - 1) := by
    rw [zpow_sub, zpow_natCast, zpow_one]
    exact mul_comm _ _
  rw [he]
  apply source_signed_original_mem_join_iff F L p ψ k (Q - 1) (NeZero.pos k)
  · simpa only [pow_one] using SourceScalarTorusConventionR4.denominator_ne_zero L Q hQ 1 Nat.one_pos
  · exact h2kp.coprime_dvd_left (dvd_mul_left k 2)
  · simpa only [pow_one] using SourceScalarTorusConventionR4.order_coprime L p Q hQ 1 Nat.one_pos
  · exact hlam

theorem exists_scalar_coset_translate_iff_reduced :
    (∃ c : fixedTorus φ 1,
      coset k (c.val * lam) = coset k (lam ^ sourceExponent F p ψ φ Q hφ hQ k a b σ)) ↔
      ((Nat.gcd k (Q - 1).natAbs /
        Nat.gcd (Nat.gcd k (Q - 1).natAbs) t.natAbs : ℕ) : ℤ) ∣
          ((sourceExponent F p ψ φ Q hφ hQ k a b σ : ℤ) - 1) := by
  rw [exists_scalar_coset_translate_iff F L p ψ φ Q hφ hQ k h2kp lam a b σ t hlam,
    reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left (Q - 1).natAbs (NeZero.pos k))]

variable (hstable : Stable φ k lam) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

include hab in
theorem labels_power_exists_scalar_iff :
    (∃ c : fixedTorus φ 1,
      SourceScalarGaloisLabelsR5.scalarLabelPower F L p ψ φ Q hφ hQ
        (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) σ
        (labels φ k lam hstable F p ψ h2kp a b ha hb) =
          SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ
            (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) c
            (labels φ k lam hstable F p ψ h2kp a b ha hb)) ↔
      (Nat.gcd k (Q - 1).natAbs : ℤ) ∣
        t * ((sourceExponent F p ψ φ Q hφ hQ k a b σ : ℤ) - 1) := by
  simp only [labels_power_eq_scalar_iff F p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab σ]
  exact exists_scalar_coset_translate_iff F L p ψ φ Q hφ hQ k h2kp lam a b σ t hlam

end Feit.FiniteSourceTwoColourCongruenceR6
