import Feit.E8CubicOriginalTernaryCosetOrderR51
import Feit.E8CubicOriginalPhaseR51
import Feit.E8CubicOriginalCosetReturnR51
import Feit.E7ToralOriginalReturnPhaseR51

/-! The original return at g determines the scalar on every point of
the prescribed power coset g^u. When u is one modulo three the SAME
residual b survives, while the phase becomes alpha^u. The resulting
nonzero-value order bounds use this actual scalar, not a new phase input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalPowerCosetOrderR51
open E8CubicOriginalPhaseR51 E8CubicOriginalCosetReturnR51
  E8CubicOriginalCosetOrderSupportR51 E8CubicOriginalTernaryCosetOrderR51
  E8CubicOriginalLeastConductorR51 CyclotomicKummerCocycle
  CosetConjugacyAverageR12

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (theta : Irr N) (X : CharacterExtensions N theta)

/-- Actual quotient evaluation propagates the prescribed return to the
power coset; the cubic residual is unchanged because u is one modulo three. -/
theorem original_power_coset_phase
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A)
    (g : A) (u : ℕ) (hu : Nat.ModEq 3 u 1) (alpha : cyclotomicClosureˣ)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hb : ∀ sigma, b sigma ^ 3 = 1)
    (hphase : ∀ sigma, scalarReturn N theta X K hK htheta hA g sigma =
      ratio alpha sigma.val * b sigma)
    (x : Coset N (g ^ u)) :
    ∀ sigma, sigma.val (X.val.closureValue x.val) =
      ((sigma.val ((alpha ^ u : cyclotomicClosureˣ) : cyclotomicClosure) /
        (alpha ^ u : cyclotomicClosureˣ)) * (b sigma : cyclotomicClosure)) *
          X.val.closureValue x.val := by
  intro sigma
  have hpower : scalarReturn N theta X K hK htheta hA (g ^ u) sigma =
      scalarReturn N theta X K hK htheta hA g sigma ^ u := by
    simp only [scalarReturn, map_pow]
  have hbu : b sigma ^ u = b sigma := by
    simpa only [pow_one] using pow_eq_pow_of_modEq hu (hb sigma)
  have hs : scalarReturn N theta X K hK htheta hA (g ^ u) sigma =
      ratio (alpha ^ u) sigma.val * b sigma := by
    rw [hpower, hphase, mul_pow, hbu, E7ToralOriginalReturnPhaseR51.ratio_power]
  have he := original_coset_scalar N theta X K hK htheta hA sigma (g ^ u) x
  change sigma.val (X.val.closureValue x.val) =
    (scalarReturn N theta X K hK htheta hA (g ^ u) sigma : cyclotomicClosure) *
      X.val.closureValue x.val at he
  simpa only [hs, Units.val_mul, ratio_val] using he

/-- Either nonzero normalized phase exponent is coprime to the entire
ternary order, as is the prescribed power u. -/
theorem original_three_phase_power_primitive
    (a : ℕ) (z : cyclotomicClosureˣ)
    (hz : IsPrimitiveRoot (z : cyclotomicClosure) (3 ^ (a + 1)))
    (j : Fin 3) (hj : j ≠ 0) (u : ℕ) (hu : Nat.ModEq 3 u 1) :
    IsPrimitiveRoot (((z ^ j.val) ^ u : cyclotomicClosureˣ) : cyclotomicClosure)
      (3 ^ (a + 1)) := by
  have hj0 : j.val ≠ 0 := by
    intro h
    exact hj (Fin.ext h)
  have hjc : j.val.Coprime 3 := by
    have hlt := j.isLt
    have hcases : j.val = 1 ∨ j.val = 2 := by omega
    rcases hcases with h | h <;> rw [h] <;> decide
  have huc : u.Coprime 3 := Nat.coprime_of_mul_modEq_one 1 (by simpa using hu)
  simpa only [Units.val_pow_eq_pow_val] using
    (hz.pow_of_coprime j.val (hjc.pow_right (a + 1))).pow_of_coprime u
      (huc.pow_right (a + 1))

/-- Both order bounds hold on each SAME nonzero power-coset value. The
residual support and alpha contribute separate deductions. -/
theorem original_power_coset_order_bounds
    (htheta : theta.field ≤ cyclotomicField 3) (hA : BrauerRealisationInput A)
    (g : A) (u : ℕ) (hu : Nat.ModEq 3 u 1)
    (a : ℕ) (ha : 0 < a) (z : cyclotomicClosureˣ)
    (hz : IsPrimitiveRoot (z : cyclotomicClosure) (3 ^ (a + 1))) (j : Fin 3)
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hb : ∀ sigma, b sigma ^ 3 = 1)
    (hphase : ∀ sigma, scalarReturn N theta X (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) htheta hA g sigma =
        ratio (z ^ j.val) sigma.val * b sigma)
    (m₀ : ℕ) (hm : Squarefree m₀)
    (hmod : RootModulus (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) b m₀)
    (hmthree : Nat.Coprime 3 m₀)
    (hlocal : ∀ ell : ℕ, ell.Prime → ell ∣ m₀ → ∀ d : ℕ, ell.Coprime d →
      ∃ sigma : (IntermediateField.restrict
          (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
        (∀ w : cyclotomicClosure, w ^ d = 1 → sigma.val w = w) ∧ b sigma ≠ 1)
    (x : Coset N (g ^ u)) (hx : X x.val ≠ 0) :
    m₀ ∣ orderOf x.val ∧ (j ≠ 0 → 3 ^ (a + 1) ∣ orderOf x.val) := by
  have hp := original_power_coset_phase N theta X (cyclotomicField 3)
    (cyclotomicField_le_closure (by decide : 0 < 3)) htheta hA g u hu
    (z ^ j.val) b hb hphase x
  have hzunit : z ^ (3 ^ (a + 1)) = 1 := Units.ext hz.pow_eq_one
  have hbeta : ((z ^ j.val) ^ u) ^ (3 ^ (a + 1)) = 1 := by
    rw [pow_right_comm (z ^ j.val) u, pow_right_comm z j.val, hzunit, one_pow, one_pow]
  refine ⟨original_residual_support_dvd_order X.val x.val hx a m₀ hm ?_
    ((z ^ j.val) ^ u) hbeta b hp hlocal, ?_⟩
  · intro ell _ held he
    subst ell
    exact (Nat.prime_three.coprime_iff_not_dvd.mp hmthree) held
  · intro hj
    exact original_ternary_phase_dvd_order X.val x.val hx a ha ((z ^ j.val) ^ u)
      (original_three_phase_power_primitive a z hz j hj u hu) b m₀ hmod hmthree hp

end Feit.E8CubicOriginalPowerCosetOrderR51
