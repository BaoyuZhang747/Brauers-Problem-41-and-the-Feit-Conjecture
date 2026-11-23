import Feit.E8CubicExactPhaseConductorR54
import Feit.E8CubicZeroPhaseObstructionR54

/-! The zero-phase conductor on the SAME original normalized extension.
The actual residual local witnesses are retained; the missing factor3 is
forced by its restricted character field, not supplied as a conductor input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicZeroPhaseConductorR54
open E8CubicOriginalPhaseR51 E8CubicOriginalLeastConductorR51
  E8CubicExactPhaseConductorR54 E8CubicZeroPhaseObstructionR54
  CyclotomicKummerCocycle

theorem conductor_eq_of_zero_phase
    {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (theta : Irr N) (X : CharacterExtensions N theta)
    (htheta : theta.field = cyclotomicField 3)
    (hA : BrauerRealisationInput A) (g : A)
    (hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N g))
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hphase : ∀ sigma, scalarReturn N theta X (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) htheta.le hA g sigma = b sigma)
    (m₀ : ℕ) (hm : RootModulus (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) b m₀)
    (hsq : Squarefree m₀) (hcop : Nat.Coprime 3 m₀)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ m₀ → ∀ d : ℕ, p.Coprime d →
      ∃ sigma : (IntermediateField.restrict
          (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
        (∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z) ∧ b sigma ≠ 1) :
    conductor X.val.field = 3 * m₀ := by
  have hzero : ∀ sigma, scalarReturn N theta X (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) htheta.le hA g sigma =
        ratio 1 sigma.val * b sigma := by
    intro sigma
    simpa [ratio] using hphase sigma
  have hquot : (3 ^ 1 * m₀) / 3 = m₀ := by
    rw [pow_one, Nat.mul_comm 3 m₀, Nat.mul_div_cancel _ (by decide : 0 < 3)]
  have hthree : ¬ X.val.field ≤ cyclotomicField ((3 ^ 1 * m₀) / 3) := by
    rw [hquot]
    exact extension_field_not_le_coprime_modulus N theta X htheta m₀ hm.1 hcop
  simpa only [pow_one] using
    conductor_eq_of_phase_and_ternary_obstruction N theta X htheta.le hA g hgen
      1 (by decide) 1 (by simp) b hzero m₀ hm hsq hcop hlocal hthree

end Feit.E8CubicZeroPhaseConductorR54
