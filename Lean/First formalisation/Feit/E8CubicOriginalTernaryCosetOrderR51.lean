import Feit.E8CubicOriginalCosetOrderSupportR51
import Feit.E8CubicOriginalTernaryUnitR51

/-! A nonzero value with the SAME primitive alpha phase forces the full
three-primary order. The finite exponent1+3^a fixes all smaller ternary
roots and the actual residual modulus, but moves alpha. The assumption
a>0 is essential and is explicit in the manuscript's cubic lemma. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalTernaryCosetOrderR51
open E8CubicOriginalCosetOrderSupportR51 E8CubicOriginalFiniteLocalLiftR51
  E8CubicOriginalPureFourR51 E8CubicOriginalTernaryUnitR51
  E8CubicOriginalLeastConductorR51 FiniteCyclotomicExponentTests

theorem original_coprime_roots_fixed
    (r s : ℕ) (hcop : r.Coprime s)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hr : ∀ z : cyclotomicClosure, z ^ r = 1 → sigma z = z)
    (hs : ∀ z : cyclotomicClosure, z ^ s = 1 → sigma z = z)
    (z : cyclotomicClosure) (hz : z ^ (r * s) = 1) : sigma z = z := by
  by_cases hz0 : z = 0
  · simp only [hz0, map_zero]
  have ha : sigma (z ^ r) = z ^ r := hs _ (by rw [← pow_mul]; exact hz)
  have hb : sigma (z ^ s) = z ^ s := hr _ (by rw [← pow_mul, Nat.mul_comm]; exact hz)
  have he : sigma z / z = 1 := (pow_eq_one_iff_of_coprime hcop).mp ⟨by
    rw [div_pow, ← map_pow, ha, div_self (pow_ne_zero _ hz0)], by
    rw [div_pow, ← map_pow, hb, div_self (pow_ne_zero _ hz0)]⟩
  exact (div_eq_one_iff_eq hz0).mp he

/-- beta is the actual alpha^u0 on the prescribed coset; its exact
primitive order is retained after the admissible u0 correction. -/
theorem original_ternary_phase_dvd_order
    {A : Type*} [Group A] [Finite A] (X : Irr A) (h : A) (hX : X h ≠ 0)
    (a : ℕ) (ha : 0 < a) (beta : cyclotomicClosureˣ)
    (hbeta : IsPrimitiveRoot (beta : cyclotomicClosure) (3 ^ (a + 1)))
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (m₀ : ℕ) (hm : RootModulus (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) b m₀)
    (hmthree : Nat.Coprime 3 m₀)
    (hphase : ∀ sigma, sigma.val (X.closureValue h) =
      ((sigma.val (beta : cyclotomicClosure) / beta) * (b sigma : cyclotomicClosure)) *
        X.closureValue h) : 3 ^ (a + 1) ∣ orderOf h := by
  by_contra hnot
  let m := 3 ^ (a + 1)
  let D := ordCompl[3] (orderOf h) * m₀
  have hmpos : 0 < m := pow_pos (by decide) _
  letI : NeZero m := ⟨hmpos.ne'⟩
  have hDpos : 0 < D := Nat.mul_pos (Nat.ordCompl_pos 3 (orderOf_pos h).ne') hm.1
  have hDcop : Nat.Coprime 3 D :=
    (Nat.coprime_ordCompl Nat.prime_three (orderOf_pos h).ne').mul_right hmthree
  obtain ⟨u, hu, hured⟩ := exists_original_last_ternary_unit a ha
  have huc : ZMod.unitsMap (Nat.ordCompl_dvd m 3) u = 1 := by
    apply Units.ext
    have hc : ordCompl[3] m = 1 := Nat.ordCompl_self_pow Nat.prime_three
    letI : Subsingleton (ZMod (ordCompl[3] m)) := by rw [hc]; infer_instance
    exact Subsingleton.elim _ _
  obtain ⟨tau, hext, hfixD⟩ := exists_original_finite_local_lift m D 3 hDpos
    Nat.prime_three hDcop (automorphism m u) (by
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
  have hb : b sigma = 1 := by
    apply hm.2
    intro z hz
    apply hfixD
    dsimp only [D]
    rw [Nat.mul_comm (ordCompl[3] (orderOf h)), pow_mul, hz, one_pow]
  have hv : (orderOf h).factorization 3 ≤ a := by
    have hn := (Nat.prime_three.pow_dvd_iff_le_factorization (orderOf_pos h).ne').not.mp hnot
    omega
  have hord : orderOf h ∣ 3 ^ a * D := by
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (orderOf h) 3
    calc
      orderOf h = 3 ^ (orderOf h).factorization 3 * ordCompl[3] (orderOf h) := hmul.symm
      _ ∣ 3 ^ a * D := Nat.mul_dvd_mul (pow_dvd_pow 3 hv)
        (dvd_mul_right (ordCompl[3] (orderOf h)) m₀)
  have hfixh : sigma.val (X.closureValue h) = X.closureValue h := by
    apply original_character_value_fixed X h tau
    intro z hz
    apply original_coprime_roots_fixed (3 ^ a) D (hDcop.pow_left a) tau hsmall hfixD
    obtain ⟨k, hk⟩ := hord
    rw [hk, pow_mul, hz, one_pow]
  have hmove : tau (beta : cyclotomicClosure) ≠ beta := by
    have he := lifted_root_action (dvd_refl m) u (1 + 3 ^ a)
      (by simpa only [ZMod.unitsMap_self, MonoidHom.id_apply] using hu)
      tau hext (beta : cyclotomicClosure) hbeta.pow_eq_one
    intro hsame
    have hp : (beta : cyclotomicClosure) ^ (3 ^ a) = 1 := by
      rw [hsame, pow_add, pow_one] at he
      exact mul_left_cancel₀ (Units.ne_zero beta) (he.symm.trans (mul_one _).symm)
    exact hbeta.pow_ne_one_of_pos_of_lt (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
      (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 3) (Nat.lt_succ_self a)) hp
  have hz : X.closureValue h ≠ 0 := by
    intro he
    apply hX
    simpa only [Irr.closureValue_coe, IntermediateField.coe_zero] using
      congrArg (fun z : cyclotomicClosure => (z : ℂ)) he
  have he := hphase sigma
  rw [hfixh, hb, Units.val_one, mul_one] at he
  have hratio : sigma.val (beta : cyclotomicClosure) / beta = 1 :=
    mul_right_cancel₀ hz (by simpa only [one_mul] using he.symm)
  exact hmove ((div_eq_one_iff_eq (Units.ne_zero beta)).mp hratio)

end Feit.E8CubicOriginalTernaryCosetOrderR51
