import Feit.CanonicalCyclicExtension
import Mathlib.Data.Nat.Prime.Basic

/-! The rational and Q(i) cases of the original large-Ree argument.
The upper character is constructed by the existing canonical extension
theorem. Odd order and containment in the actual fourth cyclotomic field
discharge its root-exclusion premise; no extension or return is an input.
This file does not treat the two cubic-field characters. -/
noncomputable section
set_option Elab.async false
namespace Feit.ReeOddCanonicalUpperR37

/-- An odd-prime primitive root cannot belong to the actual Q(i) field. -/
theorem odd_prime_root_not_mem_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {z : ℂ} (hz : IsPrimitiveRoot z p) : z ∉ cyclotomicField 4 := by
  intro hmem
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hcop : p.Coprime 4 := by
    simpa using (Nat.coprime_pow_right_iff (by decide : 0 < 2) p 2).mpr
      (hp.odd_of_ne_two hp2).coprime_two_right
  have hle : cyclotomicField p ≤ cyclotomicField 4 := by
    rw [cyclotomicField_eq_adjoin_primitiveRoot hp.pos hz]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hmem
  have heq : cyclotomicField p = cyclotomicField 1 := by
    calc
      cyclotomicField p = cyclotomicField p ⊓ cyclotomicField 4 :=
        (inf_eq_left.mpr hle).symm
      _ = cyclotomicField 1 := by
        rw [cyclotomicField_inf hp.pos (by decide), hcop.gcd_eq_one]
  have hdim := congrArg (fun E : IntermediateField ℚ ℂ => Module.finrank ℚ E) heq
  rw [cyclotomicField_finrank, cyclotomicField_finrank,
    Nat.totient_prime hp, Nat.totient_one] at hdim
  have hpge := hp.two_le
  omega

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (theta : Irr N)

/-- The original odd cyclic quotient gives its unique actual K-valued upper. -/
theorem exists_unique_upper
    (hA : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (r : ℕ) (hr : Odd r) (hperiod : Nat.card (A ⧸ N) = r)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicField 4)
    (htheta : theta.field ≤ K) :
    ∃! X : CharacterExtensions N theta, X.val.field ≤ K := by
  letI : FiniteDimensional ℚ K := FiniteDimensional.of_injective
    (IntermediateField.inclusion hK).toLinearMap
    (IntermediateField.inclusion hK).injective
  apply CanonicalCyclicExtension.exists_unique N theta hA hinv K
    (hK.trans (cyclotomicField_le_closure (by decide : 0 < 4))) htheta
  intro p hp hpd z hz hmem
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    exact hr.not_two_dvd_nat (hperiod ▸ hpd)
  exact odd_prime_root_not_mem_four hp hp2 hz (hK hmem)

end Feit.ReeOddCanonicalUpperR37
