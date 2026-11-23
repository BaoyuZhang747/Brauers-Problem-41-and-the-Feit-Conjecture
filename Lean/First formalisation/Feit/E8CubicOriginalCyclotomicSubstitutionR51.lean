import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Int.Basic

/-! Exact cyclotomic divisibility used by the original depletion step. -/
namespace Feit.E8CubicOriginalCyclotomicSubstitutionR51

noncomputable def cyclotomicNorm (n Q : ℕ) : ℕ :=
  ((Polynomial.cyclotomic n ℤ).eval (Q : ℤ)).natAbs

/-- Universal prime substitution, applied to the SAME integer Q. -/
theorem cyclotomicNorm_dvd_prime_power (n Q p : ℕ) (hp : p.Prime)
    (hpn : ¬p ∣ n) : cyclotomicNorm n Q ∣ cyclotomicNorm n (Q ^ p) := by
  have h := congrArg (fun P : Polynomial ℤ => (P.eval (Q : ℤ)).natAbs)
    (Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hpn ℤ)
  refine ⟨((Polynomial.cyclotomic (n * p) ℤ).eval (Q : ℤ)).natAbs, ?_⟩
  simpa only [cyclotomicNorm, Polynomial.expand_eval, Polynomial.eval_mul,
    Int.natAbs_mul, Nat.cast_pow, Nat.mul_comm] using h

end Feit.E8CubicOriginalCyclotomicSubstitutionR51
