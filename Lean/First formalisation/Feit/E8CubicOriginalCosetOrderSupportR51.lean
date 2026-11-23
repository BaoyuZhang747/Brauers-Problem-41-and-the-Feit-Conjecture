import Feit.E8CubicOriginalResidualConductorR51
import Feit.B3UnitaryQuadraticFieldChoiceR44

/-! The SAME nonzero original character value forces the residual support
into the order of its group element. The finite witness fixes both that
order's roots and the actual alpha roots, so alpha cannot cancel a
nontrivial residual. No whole coset-conductor bound is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalCosetOrderSupportR51

theorem original_root_fixed_value
    (d : ℕ) (hd : 0 < d) (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : cyclotomicClosure, z ^ d = 1 → sigma z = z)
    (z : cyclotomicClosure) (hz : (z : ℂ) ∈ cyclotomicField d) : sigma z = z := by
  letI : NeZero d := ⟨hd.ne'⟩
  let xi := CanonicalCyclicExtension.primitiveRoot d
  have hxi : IsPrimitiveRoot xi d := CanonicalCyclicExtension.primitiveRoot_isPrimitive d
  have hrelative : IntermediateField.restrict (cyclotomicField_le_closure hd) =
      IntermediateField.adjoin ℚ {xi} := by
    apply IntermediateField.lift_injective cyclotomicClosure
    rw [IntermediateField.lift_restrict, IntermediateField.lift_adjoin_simple]
    exact cyclotomicField_eq_adjoin_primitiveRoot hd
      (hxi.map_of_injective (f := cyclotomicClosure.subtype) Subtype.val_injective)
  have hfixfield : sigma ∈ (IntermediateField.restrict
      (cyclotomicField_le_closure hd)).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff, hrelative]
    apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ sigma).mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hfix xi hxi.pow_eq_one
  exact (IntermediateField.mem_fixingSubgroup_iff _ sigma).mp hfixfield z
    ((IntermediateField.mem_restrict _ z).mpr hz)

/-- Reuse the actual trace/eigenvalue theorem at orderOf h, independently
of any chosen exponent for the whole group. -/
theorem original_character_value_fixed
    {A : Type*} [Group A] [Finite A] (X : Irr A) (h : A)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : cyclotomicClosure, z ^ orderOf h = 1 → sigma z = z) :
    sigma (X.closureValue h) = X.closureValue h := by
  apply original_root_fixed_value (orderOf h) (orderOf_pos h) sigma hfix
  simpa only [Irr.closureValue_coe, Irr.realization_character] using
    B3UnitaryQuadraticFieldChoiceR44.value_mem_cyclotomic_order X.realization h

/-- Every supported prime divides the order of the SAME nonzero coset
element. Here beta is the actual alpha^u0 phase on that coset. -/
theorem original_residual_support_dvd_order
    {A : Type*} [Group A] [Finite A] (X : Irr A) (h : A) (hX : X h ≠ 0)
    (a m₀ : ℕ) (hm : Squarefree m₀)
    (hthree : ∀ ell : ℕ, ell.Prime → ell ∣ m₀ → ell ≠ 3)
    (beta : cyclotomicClosureˣ) (hbeta : beta ^ (3 ^ (a + 1)) = 1)
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hphase : ∀ sigma, sigma.val (X.closureValue h) =
      ((sigma.val (beta : cyclotomicClosure) / beta) * (b sigma : cyclotomicClosure)) *
        X.closureValue h)
    (hlocal : ∀ ell : ℕ, ell.Prime → ell ∣ m₀ → ∀ d : ℕ, ell.Coprime d →
      ∃ sigma : (IntermediateField.restrict
          (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
        (∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z) ∧ b sigma ≠ 1) :
    m₀ ∣ orderOf h := by
  rw [← Nat.prod_primeFactors_of_squarefree hm]
  apply Finset.prod_primes_dvd (orderOf h)
  · intro ell hell
    exact (Nat.prime_of_mem_primeFactors hell).prime
  · intro ell hell
    have hp := Nat.prime_of_mem_primeFactors hell
    have hpm := Nat.dvd_of_mem_primeFactors hell
    by_contra hnot
    have hc : ell.Coprime (orderOf h * 3 ^ (a + 1)) :=
      (hp.coprime_iff_not_dvd.mpr hnot).mul_right
        ((hp.coprime_iff_not_dvd.mpr (by
          intro hd
          exact hthree ell hp hpm ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd))).pow_right _)
    obtain ⟨sigma, hfix, hne⟩ := hlocal ell hp hpm (orderOf h * 3 ^ (a + 1)) hc
    have hfixh : sigma.val (X.closureValue h) = X.closureValue h := by
      apply original_character_value_fixed X h sigma.val
      intro z hz
      apply hfix
      rw [pow_mul, hz, one_pow]
    have hfixbeta : sigma.val (beta : cyclotomicClosure) = beta := by
      apply hfix
      rw [Nat.mul_comm (orderOf h), pow_mul]
      have hb : (beta : cyclotomicClosure) ^ (3 ^ (a + 1)) = 1 := congrArg Units.val hbeta
      rw [hb, one_pow]
    have hz : X.closureValue h ≠ 0 := by
      intro he
      apply hX
      simpa only [Irr.closureValue_coe, IntermediateField.coe_zero] using
        congrArg (fun z : cyclotomicClosure => (z : ℂ)) he
    have he := hphase sigma
    rw [hfixh, hfixbeta, div_self (Units.ne_zero beta), one_mul] at he
    apply hne
    apply Units.ext
    exact (mul_right_cancel₀ hz (by simpa only [one_mul] using he.symm) :
      (b sigma : cyclotomicClosure) = 1)

end Feit.E8CubicOriginalCosetOrderSupportR51
