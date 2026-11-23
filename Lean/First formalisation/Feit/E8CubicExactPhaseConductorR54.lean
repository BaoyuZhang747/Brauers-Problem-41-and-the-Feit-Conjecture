import Feit.E8CubicExactFieldReturnR54
import Feit.E8CubicExactConductorAssemblyR54
import Feit.E8CubicTernaryRemovalWitnessR54

/-! The same normalized extension has the exact conductor obtained from
its phase and residual. The residual hypotheses are the outputs of the
existing single-selection theorem, including actual local automorphisms.
The first endpoint leaves only the ternary obstruction to its caller;
the nonzero-phase endpoint constructs that obstruction itself. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicExactPhaseConductorR54
open E8CubicOriginalPhaseR51 E8CubicOriginalLeastConductorR51
  E8CubicExactFieldReturnR54 E8CubicExactConductorAssemblyR54
  E8CubicOriginalCosetOrderSupportR51 E8CubicTernaryRemovalWitnessR54
  CyclotomicKummerCocycle

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (theta : Irr N) (X : CharacterExtensions N theta)
  (htheta : theta.field ≤ cyclotomicField 3) (hA : BrauerRealisationInput A) (g : A)
  (hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N g))

include hgen

/-- Actual local residual movement supplies every nonternary prime removal;
the caller supplies only the separate ternary obstruction. -/
theorem conductor_eq_of_phase_and_ternary_obstruction
    (e : ℕ) (he : 0 < e) (alpha : cyclotomicClosureˣ)
    (halpha : alpha ^ (3 ^ e) = 1)
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hphase : ∀ sigma, E8CubicOriginalPhaseR51.scalarReturn N theta X
      (cyclotomicField 3) (cyclotomicField_le_closure (by decide : 0 < 3))
      htheta hA g sigma = ratio alpha sigma.val * b sigma)
    (m₀ : ℕ) (hm : RootModulus (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) b m₀)
    (hsq : Squarefree m₀) (hcop : Nat.Coprime 3 m₀)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ m₀ → ∀ d : ℕ, p.Coprime d →
      ∃ sigma : (IntermediateField.restrict
          (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
        (∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z) ∧ b sigma ≠ 1)
    (hthree : ¬ X.val.field ≤ cyclotomicField ((3 ^ e * m₀) / 3)) :
    conductor X.val.field = 3 ^ e * m₀ := by
  have hpos : 0 < 3 ^ e * m₀ := Nat.mul_pos (pow_pos (by decide) _) hm.1
  have hupper : X.val.field ≤ cyclotomicField (3 ^ e * m₀) := by
    exact field_le_cyclotomic_of_phase N theta X (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) htheta hA g hgen
      (3 ^ e * m₀) hpos
      (cyclotomicField_le_of_dvd
        (dvd_mul_of_dvd_left (dvd_pow_self 3 he.ne') m₀)) alpha
      (by rw [pow_mul, halpha, one_pow]) b hphase m₀ hm (dvd_mul_left _ _)
  apply conductor_eq_of_prime_removal_obstructions X.val.field _ hpos hupper
  intro p hp hpM
  by_cases hp3 : p = 3
  · simpa only [hp3] using hthree
  have hpm : p ∣ m₀ := (hp.dvd_mul.mp hpM).resolve_left (fun h =>
    hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)))
  obtain ⟨k, hmk⟩ := hpm
  have hpm : p ∣ m₀ := ⟨k, hmk⟩
  have hpk : p.Coprime k := Nat.coprime_of_squarefree_mul (hmk ▸ hsq)
  have hkd : p.Coprime (3 ^ e * k) :=
    ((hcop.coprime_dvd_right hpm).symm.pow_right e).mul_right hpk
  obtain ⟨sigma, hfix, hb⟩ := hlocal p hp hpm (3 ^ e * k) hkd
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by
    intro hk
    have hzero : m₀ = 0 := by rw [hmk, hk, mul_zero]
    exact hm.1.ne' hzero)
  have hd : 0 < 3 ^ e * k := Nat.mul_pos (pow_pos (by decide) _) hkpos
  have hquot : (3 ^ e * m₀) / p = 3 ^ e * k := by
    have hx : 3 ^ e * m₀ = (3 ^ e * k) * p := by rw [hmk]; ac_rfl
    rw [hx, Nat.mul_div_cancel _ hp.pos]
  rw [hquot]
  apply field_not_le_of_residual_move N theta X (cyclotomicField 3)
    (cyclotomicField_le_closure (by decide : 0 < 3)) htheta hA g hgen
    (cyclotomicField (3 ^ e * k)) alpha b hphase sigma
  · exact fun z hz => original_root_fixed_value _ hd sigma.val hfix z hz
  · apply hfix
    have ha : (alpha : cyclotomicClosure) ^ (3 ^ e) = 1 :=
      congrArg Units.val halpha
    rw [pow_mul, ha, one_pow]
  · exact hb

/-- For nonzero phase the retained last-layer witness also removes the
ternary prime, yielding the complete least-conductor formula. -/
theorem conductor_eq_of_nonzero_phase
    (a : ℕ) (ha : 0 < a) (alpha : cyclotomicClosureˣ)
    (halpha : IsPrimitiveRoot (alpha : cyclotomicClosure) (3 ^ (a + 1)))
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hphase : ∀ sigma, E8CubicOriginalPhaseR51.scalarReturn N theta X
      (cyclotomicField 3) (cyclotomicField_le_closure (by decide : 0 < 3))
      htheta hA g sigma = ratio alpha sigma.val * b sigma)
    (m₀ : ℕ) (hm : RootModulus (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) b m₀)
    (hsq : Squarefree m₀) (hcop : Nat.Coprime 3 m₀)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ m₀ → ∀ d : ℕ, p.Coprime d →
      ∃ sigma : (IntermediateField.restrict
          (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
        (∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z) ∧ b sigma ≠ 1) :
    conductor X.val.field = 3 ^ (a + 1) * m₀ := by
  apply conductor_eq_of_phase_and_ternary_obstruction N theta X htheta hA g hgen
    (a + 1) (Nat.succ_pos _) alpha
    (Units.ext halpha.pow_eq_one) b hphase m₀ hm hsq hcop hlocal
  obtain ⟨sigma, hfix, hmove, hb⟩ :=
    exists_ternary_removal_witness a ha alpha halpha b m₀ hm hcop
  have hquot : (3 ^ (a + 1) * m₀) / 3 = 3 ^ a * m₀ := by
    have hx : 3 ^ (a + 1) * m₀ = (3 ^ a * m₀) * 3 := by rw [pow_succ]; ac_rfl
    rw [hx, Nat.mul_div_cancel _ (by decide : 0 < 3)]
  rw [hquot]
  apply field_not_le_of_phase_move N theta X (cyclotomicField 3)
    (cyclotomicField_le_closure (by decide : 0 < 3)) htheta hA g hgen
    (cyclotomicField (3 ^ a * m₀)) alpha b hphase sigma
  · exact fun z hz => original_root_fixed_value _ (Nat.mul_pos (pow_pos (by decide) _) hm.1)
      sigma.val hfix z hz
  · exact hmove
  · exact hb

end Feit.E8CubicExactPhaseConductorR54
