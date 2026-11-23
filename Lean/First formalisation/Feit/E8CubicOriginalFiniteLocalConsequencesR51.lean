import Feit.CubicCosetResidueR12
import Feit.E8CubicOriginalFiniteResidueR51
import Feit.E8CubicOriginalLeastConductorR51
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Associated

/-! Finite local consequences for the original cubic argument. A finite
CRT lift need fix only the prime-to-ell part of the actual group exponent
to force norm divisibility. For minimality a separate finite lift can be
chosen for each candidate modulus. No globally inertial automorphism or
infinite prime-unit construction is required. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalFiniteLocalConsequencesR51
open CyclotomicCharacterResidueR12

variable {A : Type*} [Group A] [Finite A]

/-- The finite local twist is nontrivial cubic, hence has nontrivial prime-to-ell
part. The original X(g) becomes zero in a genuine residue field. -/
theorem original_prime_dvd_norm_finite
    (X : Irr A) (g : A) (n : ℕ) (hn : X g * star (X g) = (n : ℂ))
    (ell : ℕ) (hell : ell.Prime) (hellthree : ell ≠ 3)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : cyclotomicClosure,
      z ^ ordCompl[ell] (Monoid.exponent A) = 1 → sigma z = z)
    (omega : cyclotomicClosure) (hcube : omega ^ 3 = 1) (hne : omega ≠ 1)
    (htwist : sigma (characterInField X.realization.character
        (field_le_closure X.realization) g) =
      omega * characterInField X.realization.character
        (field_le_closure X.realization) g) : ell ∣ n := by
  letI : Fact ell.Prime := ⟨hell⟩
  obtain ⟨P, hP, hPo, hchar⟩ := CyclotomicIntegralResidueR12.exists_prime_residue ell hell
  letI : P.IsMaximal := hP
  letI : Field (Integers ⧸ P) := Ideal.Quotient.field P
  letI : CharP (Integers ⧸ P) ell := hchar
  let f : Integers →+* Integers ⧸ P := Ideal.Quotient.mk P
  have hnot : ¬ ell ∣ 3 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact hell.ne_one h
    · exact hellthree h
  have hregular : omega ^ (ell ^ (3 : ℕ).factorization ell) ≠ 1 := by
    simpa only [Nat.factorization_eq_zero_of_not_dvd hnot, pow_zero, pow_one] using hne
  have hz : f (value X.realization g) = 0 :=
    E8CubicOriginalFiniteResidueR51.original_value_residue_zero ell f sigma hfix X.realization g (by decide) omega hcube hregular htwist
  have hinv : X g⁻¹ = star (X g) := by
    have hi := ComplexCharacterConjugation.character_inv X.realization.representation g
    change X.realization.character g⁻¹ = star (X.realization.character g) at hi
    simpa only [Irr.realization_character] using hi
  have he : value X.realization g * value X.realization g⁻¹ = (n : Integers) := by
    have hcomplex : Function.Injective complexMap := by
      intro u v h
      apply Subtype.ext
      apply Subtype.ext
      exact h
    apply hcomplex
    simpa only [map_mul, value_complex, Irr.realization_character, hinv, map_natCast] using hn
  have hzero : (n : Integers ⧸ P) = 0 := by
    have hf := congrArg f he
    rw [map_mul, hz, zero_mul, map_natCast] at hf
    exact hf.symm
  exact (CharP.cast_eq_zero_iff (Integers ⧸ P) ell n).mp hzero

/-- The SAME natural norm is divisible by the internally selected
squarefree conductor support when every local factor is nontrivial. -/
theorem original_squarefree_dvd_norm_finite
    (X : Irr A) (g : A) (n : ℕ) (hn : X g * star (X g) = (n : ℂ))
    (m : ℕ) (hm : Squarefree m)
    (hlocal : ∀ ell : ℕ, ell.Prime → ell ∣ m →
      ell ≠ 3 ∧ ∃ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        (∀ z : cyclotomicClosure,
          z ^ ordCompl[ell] (Monoid.exponent A) = 1 → sigma z = z) ∧
        ∃ omega : cyclotomicClosure, omega ^ 3 = 1 ∧ omega ≠ 1 ∧
          sigma (characterInField X.realization.character
            (field_le_closure X.realization) g) =
          omega * characterInField X.realization.character
            (field_le_closure X.realization) g) : m ∣ n := by
  rw [← Nat.prod_primeFactors_of_squarefree hm]
  apply Finset.prod_primes_dvd n
  · intro ell hell
    exact (Nat.prime_of_mem_primeFactors hell).prime
  · intro ell hell
    have hp := Nat.prime_of_mem_primeFactors hell
    obtain ⟨hthree, sigma, hfix, omega, hcube, hne, htwist⟩ :=
      hlocal ell hp (Nat.dvd_of_mem_primeFactors hell)
    exact original_prime_dvd_norm_finite X g n hn ell hp hthree sigma hfix omega hcube hne htwist

/-- The local witness may depend on the candidate modulus d. This is the
finite CRT route to the manuscript's literal least modulus. -/
theorem original_support_isLeast_finite
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (m : ℕ) (hm : Squarefree m)
    (hmod : E8CubicOriginalLeastConductorR51.RootModulus K hK b m)
    (hlocal : ∀ ell : ℕ, ell.Prime → ell ∣ m →
      ∀ d : ℕ, ell.Coprime d →
        ∃ sigma : (IntermediateField.restrict hK).fixingSubgroup,
          (∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z) ∧ b sigma ≠ 1) :
    IsLeast {d : ℕ | E8CubicOriginalLeastConductorR51.RootModulus K hK b d} m := by
  refine ⟨hmod, ?_⟩
  intro d hd
  apply Nat.le_of_dvd hd.1
  rw [← Nat.prod_primeFactors_of_squarefree hm]
  apply Finset.prod_primes_dvd d
  · intro ell hell
    exact (Nat.prime_of_mem_primeFactors hell).prime
  · intro ell hell
    have hp := Nat.prime_of_mem_primeFactors hell
    by_contra hnot
    obtain ⟨sigma, hfix, hne⟩ := hlocal ell hp (Nat.dvd_of_mem_primeFactors hell)
      d (hp.coprime_iff_not_dvd.mpr hnot)
    exact hne (hd.2 sigma hfix)

end Feit.E8CubicOriginalFiniteLocalConsequencesR51
