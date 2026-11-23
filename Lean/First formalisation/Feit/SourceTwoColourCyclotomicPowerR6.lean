import Feit.SourceScalarCyclotomicLabelsR6
import Feit.SourceTwoColourCyclotomicExponentR6

/-! The actual cyclotomic-closure label action on the two original cosets.
The same-psi action sends the constructed label of lambda to that of lambda
raised to its derived finite-root exponent. A prescribed exponent acting on
the original psi(lambda) therefore gives the literal original-lambda coset
and gcd criteria. All statements concern actual scalar labels; the separate
canonical-character covariance and Clifford packet transport are not assumed
or proved by this module. -/

noncomputable section
namespace Feit.SourceTwoColourCyclotomicPowerR6
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6 ScalarCosetStabilizerR3
open FiniteSourceTwoColourTranslateR6 FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3
open SourceTwoColourCyclotomicExponentR6 SourceScalarCyclotomicExponentR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (hstable : Stable φ k lam) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

theorem labels_power (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ
      (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) τ
      (labels φ k lam hstable F p ψ h2kp a b ha hb) =
        labels φ k (lam ^ sourceExponent L Q hQ k a b τ)
          (FiniteSourceTwoColourPowerR6.stable_pow φ k lam hstable _)
          F p ψ h2kp a b ha hb := by
  classical
  let u := sourceExponent L Q hQ k a b τ
  let t := toTorus φ (2 * k) lam (largeStable φ k lam hstable) F p ψ h2kp
    (rank k a b) (two_k_le_rank k ha hb) ⟨lam, self_mem_support _ _⟩
  let ep := SourceScalarCyclotomicLabelsR6.scalarPowerPermutation F L p ψ φ Q hφ hQ
    (rank k a b).factorial (Nat.factorial_pos _) τ
  let eo := SourceScalarCyclotomicLabelsR6.boundedScalarPermutation F L p ψ φ Q hφ hQ
    (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) τ
  have hu : Function.Injective (fun x : fixedTorus φ (rank k a b).factorial => x ^ u) :=
    ep.injective
  apply Subtype.ext
  funext o
  obtain ⟨o, rfl⟩ := eo.surjective o
  rw [SourceScalarCyclotomicLabelsR6.scalarLabelPower_apply]
  obtain ⟨x, hx⟩ := Quotient.exists_rep o.val
  have hx' : Quotient.mk _ (ep x) = (eo o).val := by
    change SourceScalarCyclotomicLabelsR6.scalarOrbitPower F L p ψ φ Q hφ hQ
      (rank k a b).factorial (Nat.factorial_pos _) τ (Quotient.mk _ x) =
        SourceScalarCyclotomicLabelsR6.scalarOrbitPower F L p ψ φ Q hφ hQ
          (rank k a b).factorial (Nat.factorial_pos _) τ o.val
    exact congrArg _ hx
  rw [labels_apply φ k lam hstable F p ψ h2kp a b ha hb o x hx,
    labels_apply φ k (lam ^ u) (FiniteSourceTwoColourPowerR6.stable_pow φ k lam hstable u)
      F p ψ h2kp a b ha hb (eo o) (ep x) hx']
  exact (FiniteSourceTwoColourPowerR6.scalarColour_pow φ (rank k a b).factorial
    u hu t x k a b).symm

theorem labels_power_eq_scalar_iff (hab : a ≠ b)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (c : fixedTorus φ 1) :
    SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ
      (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) τ
      (labels φ k lam hstable F p ψ h2kp a b ha hb) =
        SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ
          (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) c
          (labels φ k lam hstable F p ψ h2kp a b ha hb) ↔
      coset k (c.val * lam) = coset k (lam ^ sourceExponent L Q hQ k a b τ) := by
  rw [labels_power]
  exact eq_comm.trans (labels_scalar_eq_iff F p ψ φ Q hφ hQ k h2kp lam
    (lam ^ sourceExponent L Q hQ k a b τ) hstable
    (FiniteSourceTwoColourPowerR6.stable_pow φ k lam hstable _) a b ha hb hab c)

variable (hab : a ≠ b) (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ)
  (hu : (τ (psiValue L p ψ lam) : ℂ) = ((ψ lam).val : ℂ) ^ u)
  (t : ℤ) (hlam : (ψ lam).val ^ (Q - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)

include hab hu hlam in
theorem labels_power_exists_scalar_iff_gcd :
    (∃ c : fixedTorus φ 1,
      SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ
        (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) τ
        (labels φ k lam hstable F p ψ h2kp a b ha hb) =
          SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ
            (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) c
            (labels φ k lam hstable F p ψ h2kp a b ha hb)) ↔
      (Nat.gcd k (Q - 1).natAbs : ℤ) ∣ t * ((u : ℤ) - 1) := by
  simp only [labels_power_eq_scalar_iff F L p ψ φ Q hφ hQ k h2kp lam
    hstable a b ha hb hab τ]
  exact coset_translate_iff_prescribed F L p ψ φ Q hφ hQ k h2kp lam hstable
    a b ha hb τ u hu t hlam

include hab hu hlam in
theorem labels_power_exists_scalar_iff_reduced :
    (∃ c : fixedTorus φ 1,
      SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ
        (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) τ
        (labels φ k lam hstable F p ψ h2kp a b ha hb) =
          SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ
            (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) c
            (labels φ k lam hstable F p ψ h2kp a b ha hb)) ↔
      ((Nat.gcd k (Q - 1).natAbs /
        Nat.gcd (Nat.gcd k (Q - 1).natAbs) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  simp only [labels_power_eq_scalar_iff F L p ψ φ Q hφ hQ k h2kp lam
    hstable a b ha hb hab τ]
  exact coset_translate_iff_reduced F L p ψ φ Q hφ hQ k h2kp lam hstable
    a b ha hb τ u hu t hlam

end Feit.SourceTwoColourCyclotomicPowerR6
