import Feit.Conductor
import Feit.ExtensionGaloisActions
import Mathlib.Tactic.NormNum

/-! The factor3 in the zero-phase conductor comes from the actual restricted
character field, not an extra Galois automorphism or an assumed conductor.
Only the already proved cyclotomic intersection and degree are used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicZeroPhaseObstructionR54

theorem field_not_le_coprime_modulus
    (K : IntermediateField ℚ ℂ) (m₀ : ℕ) (hm : 0 < m₀)
    (hcop : Nat.Coprime 3 m₀) (hFc : cyclotomicField 3 ≤ K) :
    ¬ K ≤ cyclotomicField m₀ := by
  intro hK
  have hle : cyclotomicField 3 ≤ cyclotomicField m₀ := hFc.trans hK
  have heq : cyclotomicField 3 = cyclotomicField 1 := by
    calc
      cyclotomicField 3 = cyclotomicField 3 ⊓ cyclotomicField m₀ :=
        (inf_eq_left.mpr hle).symm
      _ = cyclotomicField 1 := by
        rw [cyclotomicField_inf (by decide) hm, hcop.gcd_eq_one]
  have hdim := congrArg (fun E : IntermediateField ℚ ℂ => Module.finrank ℚ E) heq
  rw [cyclotomicField_finrank, cyclotomicField_finrank,
    Nat.totient_prime Nat.prime_three, Nat.totient_one] at hdim
  norm_num at hdim

/-- Apply the obstruction to the SAME extension through its actual
restriction. Equality of the restricted field with Fc is explicit. -/
theorem extension_field_not_le_coprime_modulus
    {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (theta : Irr N) (X : CharacterExtensions N theta)
    (htheta : theta.field = cyclotomicField 3)
    (m₀ : ℕ) (hm : 0 < m₀) (hcop : Nat.Coprime 3 m₀) :
    ¬ X.val.field ≤ cyclotomicField m₀ := by
  apply field_not_le_coprime_modulus X.val.field m₀ hm hcop
  rw [← htheta]
  exact CharacterExtensions.field_le N theta X

end Feit.E8CubicZeroPhaseObstructionR54
