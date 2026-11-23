import Feit.E8CubicOriginalPowerCosetOrderR51
import Feit.E8CubicOriginalFiniteLocalConsequencesR51

/-! Every norm on the actual power coset is divisible by the SAME
selected residual modulus. The finite local witness fixes the exact
prime-to-ell group exponent and alpha roots simultaneously; its nontrivial
cubic residual is then the actual scalar on the given character value. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalPowerCosetNormR51
open E8CubicOriginalPowerCosetOrderR51 E8CubicOriginalPhaseR51
  E8CubicOriginalFiniteLocalConsequencesR51 CyclotomicKummerCocycle
  CosetConjugacyAverageR12

/-- The original finite local witness supplies all hypotheses of the
actual integral-residue norm deduction, including the SAME scalar value. -/
theorem original_same_phase_norm_divisibility
    {A : Type*} [Group A] [Finite A] (X : Irr A) (g : A)
    (n : ℕ) (hn : X g * star (X g) = (n : ℂ))
    (a m₀ : ℕ) (hm : Squarefree m₀) (hmthree : Nat.Coprime 3 m₀)
    (beta : cyclotomicClosureˣ) (hbeta : beta ^ (3 ^ (a + 1)) = 1)
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hb : ∀ sigma, b sigma ^ 3 = 1)
    (hphase : ∀ sigma, sigma.val (X.closureValue g) =
      ((sigma.val (beta : cyclotomicClosure) / beta) * (b sigma : cyclotomicClosure)) *
        X.closureValue g)
    (hlocal : ∀ ell : ℕ, ell.Prime → ell ∣ m₀ → ∀ d : ℕ, ell.Coprime d →
      ∃ sigma : (IntermediateField.restrict
          (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
        (∀ w : cyclotomicClosure, w ^ d = 1 → sigma.val w = w) ∧ b sigma ≠ 1) :
    m₀ ∣ n := by
  apply original_squarefree_dvd_norm_finite X g n hn m₀ hm
  intro ell hell held
  have he3 : ell ≠ 3 := by
    intro h
    subst ell
    exact (Nat.prime_three.coprime_iff_not_dvd.mp hmthree) held
  have hcop : ell.Coprime (ordCompl[ell] (Monoid.exponent A) * 3 ^ (a + 1)) :=
    (Nat.coprime_ordCompl hell (Monoid.exponent_ne_zero_of_finite)).mul_right
      ((hell.coprime_iff_not_dvd.mpr (by
        intro hd
        exact he3 ((Nat.prime_dvd_prime_iff_eq hell Nat.prime_three).mp hd))).pow_right _)
  obtain ⟨sigma, hfix, hne⟩ := hlocal ell hell held
    (ordCompl[ell] (Monoid.exponent A) * 3 ^ (a + 1)) hcop
  refine ⟨he3, sigma.val, ?_, (b sigma : cyclotomicClosure),
    congrArg Units.val (hb sigma), ?_, ?_⟩
  · intro w hw
    apply hfix
    rw [pow_mul, hw, one_pow]
  · intro h
    exact hne (Units.ext h)
  · have hfixbeta : sigma.val (beta : cyclotomicClosure) = beta := by
      apply hfix
      rw [Nat.mul_comm (ordCompl[ell] (Monoid.exponent A)), pow_mul]
      have hp : (beta : cyclotomicClosure) ^ (3 ^ (a + 1)) = 1 :=
        congrArg Units.val hbeta
      rw [hp, one_pow]
    have he := hphase sigma
    rw [hfixbeta, div_self (Units.ne_zero beta), one_mul] at he
    exact he

/-- This is the actual original-coset input to the class norm partition:
no independent local scalar or second residual modulus is supplied. -/
theorem original_power_coset_norm_divisibility
    {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (theta : Irr N) (X : CharacterExtensions N theta)
    (htheta : theta.field ≤ cyclotomicField 3) (hA : BrauerRealisationInput A)
    (g : A) (u : ℕ) (hu : Nat.ModEq 3 u 1)
    (a : ℕ) (alpha : cyclotomicClosureˣ) (halpha : alpha ^ (3 ^ (a + 1)) = 1)
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hb : ∀ sigma, b sigma ^ 3 = 1)
    (hphase : ∀ sigma, scalarReturn N theta X (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) htheta hA g sigma =
        ratio alpha sigma.val * b sigma)
    (m₀ : ℕ) (hm : Squarefree m₀) (hmthree : Nat.Coprime 3 m₀)
    (hlocal : ∀ ell : ℕ, ell.Prime → ell ∣ m₀ → ∀ d : ℕ, ell.Coprime d →
      ∃ sigma : (IntermediateField.restrict
          (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
        (∀ w : cyclotomicClosure, w ^ d = 1 → sigma.val w = w) ∧ b sigma ≠ 1)
    (x : Coset N (g ^ u)) (n : ℕ) (hn : X x.val * star (X x.val) = (n : ℂ)) :
    m₀ ∣ n := by
  apply original_same_phase_norm_divisibility X.val x.val n hn a m₀ hm hmthree
    (alpha ^ u) (by rw [pow_right_comm, halpha, one_pow]) b hb
  · exact original_power_coset_phase N theta X (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) htheta hA g u hu alpha b hb hphase x
  · exact hlocal

end Feit.E8CubicOriginalPowerCosetNormR51
