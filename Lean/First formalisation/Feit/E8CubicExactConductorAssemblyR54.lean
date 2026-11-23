import Feit.Conductor
import Mathlib.Data.Nat.Prime.Basic

/-! The final least-conductor step in the cubic Galois argument.
The original application must supply actual prime-removal obstructions,
constructed using the SAME phase and residual character. A mere upper
cyclotomic bound or a conductor equality is not an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicExactConductorAssemblyR54

/-- Every proper divisor of an admissible cyclotomic modulus is contained
in one of its prime-removal moduli. Actual failure at every such modulus
therefore determines the literal least positive conductor. -/
theorem conductor_eq_of_prime_removal_obstructions
    (K : IntermediateField ℚ ℂ) (M : ℕ) (hM : 0 < M)
    (hupper : K ≤ cyclotomicField M)
    (hremove : ∀ p : ℕ, p.Prime → p ∣ M →
      ¬ K ≤ cyclotomicField (M / p)) : conductor K = M := by
  have hK : HasCyclotomicConductor K := ⟨M, hM, hupper⟩
  obtain ⟨k, hk⟩ := conductor_dvd_cyclotomic_index hM hupper
  by_cases hk1 : k = 1
  · simpa only [hk1, mul_one] using hk.symm
  · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
    obtain ⟨t, ht⟩ := hpk
    have hMp : M = (conductor K * t) * p := by
      rw [hk, ht]
      ac_rfl
    have hpM : p ∣ M := ⟨conductor K * t, by rw [hMp]; ac_rfl⟩
    have hdiv : conductor K ∣ M / p := by
      rw [hMp, Nat.mul_div_cancel _ hp.pos]
      exact dvd_mul_right _ _
    exact False.elim (hremove p hp hpM
      ((le_cyclotomicField_conductor hK).trans (cyclotomicField_le_of_dvd hdiv)))

end Feit.E8CubicExactConductorAssemblyR54
