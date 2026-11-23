import Feit.E8CubicOriginalTernaryCosetOrderR51

/-! Extract the retained last-layer construction as the actual witness needed
for the conductor of the SAME normalized extension. The previous coset-order
proof already constructed this finite lift; no new arithmetic is required.
The statement does not assume a character-field obstruction or conductor. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicTernaryRemovalWitnessR54
open E8CubicOriginalCosetOrderSupportR51 E8CubicOriginalFiniteLocalLiftR51
  E8CubicOriginalPureFourR51 E8CubicOriginalTernaryUnitR51
  E8CubicOriginalLeastConductorR51 E8CubicOriginalTernaryCosetOrderR51
  FiniteCyclotomicExponentTests

/-- The actual last ternary layer can be moved while every root of the
prime-removal modulus and the SAME residual character remain fixed. -/
theorem exists_ternary_removal_witness
    (a : ℕ) (ha : 0 < a) (alpha : cyclotomicClosureˣ)
    (halpha : IsPrimitiveRoot (alpha : cyclotomicClosure) (3 ^ (a + 1)))
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (m₀ : ℕ) (hm : RootModulus (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) b m₀)
    (hmthree : Nat.Coprime 3 m₀) :
    ∃ sigma : (IntermediateField.restrict
        (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
      (∀ z : cyclotomicClosure, z ^ (3 ^ a * m₀) = 1 → sigma.val z = z) ∧
      sigma.val (alpha : cyclotomicClosure) ≠ alpha ∧ b sigma = 1 := by
  let m := 3 ^ (a + 1)
  have hmpos : 0 < m := pow_pos (by decide) _
  letI : NeZero m := ⟨hmpos.ne'⟩
  obtain ⟨u, hu, hured⟩ := exists_original_last_ternary_unit a ha
  have huc : ZMod.unitsMap (Nat.ordCompl_dvd m 3) u = 1 := by
    apply Units.ext
    have hc : ordCompl[3] m = 1 := Nat.ordCompl_self_pow Nat.prime_three
    letI : Subsingleton (ZMod (ordCompl[3] m)) := by rw [hc]; infer_instance
    exact Subsingleton.elim _ _
  obtain ⟨tau, hext, hfixm⟩ := exists_original_finite_local_lift m m₀ 3 hm.1
    Nat.prime_three hmthree (automorphism m u) (by
      rw [show exponentEquiv m (automorphism m u) = u from
        (exponentEquiv m).apply_symm_apply u]
      exact huc)
  have hsmall (z : cyclotomicClosure) (hz : z ^ (3 ^ a) = 1) : tau z = z := by
    have he := lifted_root_action (pow_dvd_pow 3 (Nat.le_succ a)) u 1
      (by rw [hured]; simp only [Units.val_one, Nat.cast_one]) tau hext z hz
    simpa only [pow_one] using he
  have hfix3 (z : cyclotomicClosure) (hz : z ^ 3 = 1) : tau z = z := by
    apply hsmall
    obtain ⟨k, hk⟩ := dvd_pow_self 3 (Nat.ne_of_gt ha)
    rw [hk, pow_mul, hz, one_pow]
  have hFc : tau ∈ (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
    intro z hz
    exact original_root_fixed_value 3 (by decide) tau hfix3 z
      ((IntermediateField.mem_restrict _ z).mp hz)
  let sigma : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup := ⟨tau, hFc⟩
  have hb : b sigma = 1 := hm.2 sigma hfixm
  have hmove : tau (alpha : cyclotomicClosure) ≠ alpha := by
    have he := lifted_root_action (dvd_refl m) u (1 + 3 ^ a)
      (by simpa only [ZMod.unitsMap_self, MonoidHom.id_apply] using hu)
      tau hext (alpha : cyclotomicClosure) halpha.pow_eq_one
    intro hsame
    have hp : (alpha : cyclotomicClosure) ^ (3 ^ a) = 1 := by
      rw [hsame, pow_add, pow_one] at he
      exact mul_left_cancel₀ (Units.ne_zero alpha) (he.symm.trans (mul_one _).symm)
    exact halpha.pow_ne_one_of_pos_of_lt (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
      (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 3) (Nat.lt_succ_self a)) hp
  refine ⟨sigma, ?_, hmove, hb⟩
  exact original_coprime_roots_fixed (3 ^ a) m₀ (hmthree.pow_left a) tau hsmall hfixm

end Feit.E8CubicTernaryRemovalWitnessR54
