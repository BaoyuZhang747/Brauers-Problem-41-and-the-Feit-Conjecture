import Feit.E8CubicOriginalFiniteResidualR51
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Associated

/-! Identify the original squarefree support with the least positive root
modulus of the SAME residual b. Nontrivial genuine local inertia at each
support prime rules out every modulus missing that prime. The local lifts
and the root-modulus property of the support are supplied by the original
CRT application, not replaced by a minimality or conductor input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalLeastConductorR51

variable (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)

/-- Kernel formulation of dependence on the action on d-th roots. -/
def RootModulus (d : ℕ) : Prop :=
  0 < d ∧ ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
    (∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z) → b sigma = 1

/-- A genuinely nontrivial ell-local action detects a necessary prime
divisor of every root modulus; no minimal-modulus premise is used. -/
theorem original_local_prime_dvd_modulus
    (ell : ℕ) (hell : ell.Prime)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hfix : ∀ d : ℕ, ell.Coprime d → ∀ z : cyclotomicClosure,
      z ^ d = 1 → sigma.val z = z)
    (hne : b sigma ≠ 1) (d : ℕ) (hd : RootModulus K hK b d) : ell ∣ d := by
  by_contra hnot
  exact hne (hd.2 sigma (hfix d (hell.coprime_iff_not_dvd.mpr hnot)))

/-- Native squarefree assembly for the SAME residual and its actual local
witnesses. This is divisibility of every admissible modulus, not merely a
bound on a selected ambient field. -/
theorem original_squarefree_dvd_modulus
    (m : ℕ) (hm : Squarefree m)
    (hlocal : ∀ ell : ℕ, ell.Prime → ell ∣ m →
      ∃ sigma : (IntermediateField.restrict hK).fixingSubgroup,
        (∀ d : ℕ, ell.Coprime d → ∀ z : cyclotomicClosure,
          z ^ d = 1 → sigma.val z = z) ∧ b sigma ≠ 1)
    (d : ℕ) (hd : RootModulus K hK b d) : m ∣ d := by
  rw [← Nat.prod_primeFactors_of_squarefree hm]
  apply Finset.prod_primes_dvd d
  · intro ell hell
    exact (Nat.prime_of_mem_primeFactors hell).prime
  · intro ell hell
    have hp := Nat.prime_of_mem_primeFactors hell
    obtain ⟨sigma, hfix, hne⟩ := hlocal ell hp (Nat.dvd_of_mem_primeFactors hell)
    exact original_local_prime_dvd_modulus K hK b ell hp sigma hfix hne d hd

/-- The support product is the literal least positive root modulus once
the original CRT factorization and genuine local lifts have been bound. -/
theorem original_support_isLeast
    (m : ℕ) (hm : Squarefree m) (hmod : RootModulus K hK b m)
    (hlocal : ∀ ell : ℕ, ell.Prime → ell ∣ m →
      ∃ sigma : (IntermediateField.restrict hK).fixingSubgroup,
        (∀ d : ℕ, ell.Coprime d → ∀ z : cyclotomicClosure,
          z ^ d = 1 → sigma.val z = z) ∧ b sigma ≠ 1) :
    IsLeast {d : ℕ | RootModulus K hK b d} m := by
  refine ⟨hmod, ?_⟩
  intro d hd
  exact Nat.le_of_dvd hd.1 (original_squarefree_dvd_modulus K hK b m hm hlocal d hd)

end Feit.E8CubicOriginalLeastConductorR51
