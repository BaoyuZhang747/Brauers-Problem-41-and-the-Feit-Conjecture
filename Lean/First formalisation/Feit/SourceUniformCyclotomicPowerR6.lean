import Feit.FiniteSourceUniformTranslateR6
import Feit.SourceScalarCyclotomicLabelsR6
import Feit.SourceUniformCyclotomicExponentR6
import Feit.FiniteSourceTwoColourPowerR6

/-! Actual Qab coefficient action on the literal uniform one-colour
staircase label. The original lambda is retained, and only k prime to p
is required. In particular these statements do not import the unequal
two-colour coprimality or distinct-colour assumptions. -/

noncomputable section
namespace Feit.SourceUniformCyclotomicPowerR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 ScalarCosetStabilizerR3
open FiniteSourceUniformTranslateR6 FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3
open SourceUniformCyclotomicExponentR6 SourceScalarCyclotomicExponentR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (hstable : Stable φ k lam) (a : ℕ) (ha : 0 < a)
  [Finite (fixedTorus φ (rank k a).factorial)]

theorem labels_power (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ
      (rank k a).factorial (Nat.factorial_pos _) (rank k a) τ
      (labels φ k lam hstable a F p ψ hkp ha) =
        labels φ k (lam ^ sourceExponent L Q hQ k a τ)
          (FiniteSourceTwoColourPowerR6.stable_pow φ k lam hstable _)
          a F p ψ hkp ha := by
  classical
  let u := sourceExponent L Q hQ k a τ
  let t := toTorus φ k lam hstable F p ψ hkp
    (rank k a) (k_le_rank k ha) ⟨lam, self_mem_support _ _⟩
  let ep := SourceScalarCyclotomicLabelsR6.scalarPowerPermutation F L p ψ φ Q hφ hQ
    (rank k a).factorial (Nat.factorial_pos _) τ
  let eo := SourceScalarCyclotomicLabelsR6.boundedScalarPermutation F L p ψ φ Q hφ hQ
    (rank k a).factorial (Nat.factorial_pos _) (rank k a) τ
  have hu : Function.Injective (fun x : fixedTorus φ (rank k a).factorial => x ^ u) :=
    ep.injective
  apply Subtype.ext
  funext o
  obtain ⟨o, rfl⟩ := eo.surjective o
  rw [SourceScalarCyclotomicLabelsR6.scalarLabelPower_apply]
  obtain ⟨x, hx⟩ := Quotient.exists_rep o.val
  have hx' : Quotient.mk _ (ep x) = (eo o).val := by
    change SourceScalarCyclotomicLabelsR6.scalarOrbitPower F L p ψ φ Q hφ hQ
      (rank k a).factorial (Nat.factorial_pos _) τ (Quotient.mk _ x) =
        SourceScalarCyclotomicLabelsR6.scalarOrbitPower F L p ψ φ Q hφ hQ
          (rank k a).factorial (Nat.factorial_pos _) τ o.val
    exact congrArg _ hx
  rw [labels_apply φ k lam hstable a F p ψ hkp ha o x hx,
    labels_apply φ k (lam ^ u) (FiniteSourceTwoColourPowerR6.stable_pow φ k lam hstable u)
      a F p ψ hkp ha (eo o) (ep x) hx']
  have hm := FiniteSourceTwoColourPowerR6.torus_power_mem_coset_iff
    φ (rank k a).factorial u hu t x k
  change x.val ^ u ∈ coset k (lam ^ u) ↔ x.val ∈ coset k lam at hm
  change (if x.val ∈ coset k lam then _ else _) =
    (if x.val ^ u ∈ coset k (lam ^ u) then _ else _)
  rw [hm]

theorem labels_power_eq_scalar_iff
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (c : fixedTorus φ 1) :
    SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ
      (rank k a).factorial (Nat.factorial_pos _) (rank k a) τ
      (labels φ k lam hstable a F p ψ hkp ha) =
        SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ
          (rank k a).factorial (Nat.factorial_pos _) (rank k a) c
          (labels φ k lam hstable a F p ψ hkp ha) ↔
      coset k (c.val * lam) = coset k (lam ^ sourceExponent L Q hQ k a τ) := by
  rw [labels_power]
  exact eq_comm.trans (labels_scalar_eq_iff F L p ψ φ Q hφ hQ k hkp lam
    (lam ^ sourceExponent L Q hQ k a τ) hstable
    (FiniteSourceTwoColourPowerR6.stable_pow φ k lam hstable _) a ha c)

variable (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ)
  (hu : (τ (psiValue L p ψ lam) : ℂ) = ((ψ lam).val : ℂ) ^ u)
  (t : ℤ) (hlam : (ψ lam).val ^ (Q - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)

include hu hlam in
theorem labels_power_exists_scalar_iff_gcd :
    (∃ c : fixedTorus φ 1,
      SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ
        (rank k a).factorial (Nat.factorial_pos _) (rank k a) τ
        (labels φ k lam hstable a F p ψ hkp ha) =
          SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ
            (rank k a).factorial (Nat.factorial_pos _) (rank k a) c
            (labels φ k lam hstable a F p ψ hkp ha)) ↔
      (Nat.gcd k (Q - 1).natAbs : ℤ) ∣ t * ((u : ℤ) - 1) := by
  simp only [labels_power_eq_scalar_iff F L p ψ φ Q hφ hQ k hkp lam hstable a ha τ]
  exact coset_translate_iff_prescribed F L p ψ φ Q hφ hQ k hkp lam hstable a ha τ u hu t hlam

include hu hlam in
theorem labels_power_exists_scalar_iff_reduced :
    (∃ c : fixedTorus φ 1,
      SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ
        (rank k a).factorial (Nat.factorial_pos _) (rank k a) τ
        (labels φ k lam hstable a F p ψ hkp ha) =
          SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ
            (rank k a).factorial (Nat.factorial_pos _) (rank k a) c
            (labels φ k lam hstable a F p ψ hkp ha)) ↔
      ((Nat.gcd k (Q - 1).natAbs /
        Nat.gcd (Nat.gcd k (Q - 1).natAbs) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  simp only [labels_power_eq_scalar_iff F L p ψ φ Q hφ hQ k hkp lam hstable a ha τ]
  exact coset_translate_iff_reduced F L p ψ φ Q hφ hQ k hkp lam hstable a ha τ u hu t hlam

end Feit.SourceUniformCyclotomicPowerR6
