import Feit.E8CubicOriginalFiniteResidualR51
import Feit.PrimePowerUnitGroups

/-! The local finite-conductor deduction for the actual cubic residual.
At ell different from three the full principal-unit kernel is killed and
the same residual descends to units modulo ell. Nontriviality forces
3 dividing ell-1. No squarefree-conductor or support outcome is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalLocalConductorR51

/-- The SAME local residual descends from a prime-power modulus to its
prime modulus. The kernel is eliminated using its exact retained order. -/
theorem exists_original_prime_residual
    {ell : ℕ} (hell : ell.Prime) (hellthree : ell ≠ 3) (a : ℕ)
    (b : (ZMod (ell ^ (a + 1)))ˣ →* cyclotomicClosureˣ)
    (hcube : ∀ u, b u ^ 3 = 1) :
    ∃ bPrime : (ZMod ell)ˣ →* cyclotomicClosureˣ,
      bPrime.comp (ZMod.unitsMap (dvd_pow_self ell (Nat.succ_ne_zero a))) = b ∧
        ∀ u, bPrime u ^ 3 = 1 := by
  letI : NeZero (ell ^ (a + 1)) := ⟨pow_ne_zero _ hell.ne_zero⟩
  let pi := ZMod.unitsMap (dvd_pow_self ell (Nat.succ_ne_zero a))
  have hpi : Function.Surjective pi := ZMod.unitsMap_surjective _
  have hcop : Nat.Coprime 3 ell := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro h
    rcases (Nat.dvd_prime hell).mp h with h | h <;> omega)
  have hcard : Nat.Coprime 3 (Nat.card pi.ker) := by
    rw [PrimePowerUnitGroups.prime_reduction_kernel_card hell a]
    exact hcop.pow_right a
  have hker : pi.ker ≤ b.ker :=
    E8CubicOriginalFiniteResidualR51.cubic_residual_kills_coprime_subgroup b hcube pi.ker hcard
  let bPrime := pi.liftOfSurjective hpi ⟨b, hker⟩
  have hbar (u) : bPrime (pi u) = b u := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨bPrime, MonoidHom.ext hbar, ?_⟩
  intro u
  obtain ⟨v, rfl⟩ := hpi u
  rw [hbar]
  exact hcube v

/-- The nontrivial local cubic residual can occur only at a prime
congruent to one modulo three. -/
theorem original_nontrivial_prime_residual_support
    {ell : ℕ} (hell : ell.Prime)
    (b : (ZMod ell)ˣ →* cyclotomicClosureˣ)
    (hcube : ∀ u, b u ^ 3 = 1) (hne : ∃ u, b u ≠ 1) :
    3 ∣ ell - 1 := by
  letI : NeZero ell := ⟨hell.ne_zero⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := hne
  have horder : orderOf (b u) = 3 := orderOf_eq_prime (hcube u) hu
  have hdiv : 3 ∣ Nat.card (ZMod ell)ˣ := by
    rw [← horder]
    apply orderOf_dvd_of_pow_eq_one
    have he := congrArg b (pow_card_eq_one' (x := u))
    simpa only [map_pow, map_one] using he
  simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hell] using hdiv

end Feit.E8CubicOriginalLocalConductorR51
