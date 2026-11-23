import Feit.CanonicalCyclicExtension
import Feit.CyclicAutomorphismCharacters
import Mathlib.Data.Nat.Prime.Basic

/-! The original 3-prime-to-field-period branch for the nonsplit cusps.
The existing canonical cyclic-extension theorem chooses the actual upper;
root exclusion in Q(zeta3) is discharged from oddness and 3 not dividing
the actual quotient order. No extension or coefficient return is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalCoprimeUpperR51

theorem original_prime_root_exclusion
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {z : ℂ} (hz : IsPrimitiveRoot z p) : z ∉ cyclotomicField 3 := by
  intro hmem
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hcop : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have hpe : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h |>.resolve_left hp.ne_one
    exact hp3 hpe)
  have hle : cyclotomicField p ≤ cyclotomicField 3 := by
    rw [cyclotomicField_eq_adjoin_primitiveRoot hp.pos hz]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hmem
  have heq : cyclotomicField p = cyclotomicField 1 := by
    calc
      cyclotomicField p = cyclotomicField p ⊓ cyclotomicField 3 := (inf_eq_left.mpr hle).symm
      _ = cyclotomicField 1 := by
        rw [cyclotomicField_inf hp.pos (by decide), hcop.gcd_eq_one]
  have hdim := congrArg (fun E : IntermediateField ℚ ℂ => Module.finrank ℚ E) heq
  rw [cyclotomicField_finrank, cyclotomicField_finrank,
    Nat.totient_prime hp, Nat.totient_one] at hdim
  have hpge := hp.two_le
  omega

open CyclicAutomorphismAmbient
variable {G : Type*} [Group G] [Finite G] (phi : MulAut G) (chi : Irr G)
  (hinv : ∀ g, chi (phi g) = chi g)
  (hfield : chi.field ≤ cyclotomicField 3)
  (hodd : Odd (orderOf phi)) (hthree : ¬ 3 ∣ orderOf phi)
  (hA : BrauerRealisationInput (Ambient phi))

include hinv hfield hodd hthree hA in
theorem original_coprime_upper :
    ∃ Z : Irr (Ambient phi),
      (∀ g, Z (SemidirectProduct.inl g) = chi g) ∧ Z.field ≤ cyclotomicField 3 := by
  have htheta : (normalCharacter phi chi).field ≤ cyclotomicField 3 := by
    rw [normalCharacter_field]
    exact hfield
  obtain ⟨X, hX, _⟩ := CanonicalCyclicExtension.exists_unique
    (normal phi) (normalCharacter phi chi) hA
    (normalCharacter_invariant phi chi hinv) (cyclotomicField 3)
    (cyclotomicField_le_closure (by decide)) htheta (by
      intro p hp hpd z hz
      have hpd' : p ∣ orderOf phi := by simpa only [quotient_card] using hpd
      have hp2 : p ≠ 2 := fun he => hodd.not_two_dvd_nat (he ▸ hpd')
      have hp3 : p ≠ 3 := fun he => hthree (he ▸ hpd')
      exact original_prime_root_exclusion hp hp2 hp3 hz)
  refine ⟨X.val, ?_, hX⟩
  intro g
  simpa only [normalEquiv_val, normalCharacter_apply, MulEquiv.symm_apply_apply]
    using X.property (normalEquiv phi g)

end Feit.E8CubicOriginalCoprimeUpperR51
