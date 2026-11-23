import Feit.E8CubicOriginalResidualCoordinatesR51

/-! Identify the SAME residual at an actual closure automorphism with its
residue-unit character at k. Only roots of the original element order d
are tested; the support modulus divides d. No new residual is selected. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalGlobalResidueActionR51
open FiniteCyclotomicExponentTests CyclicNormGaloisRestriction

theorem original_exponent_reduction_of_power
    (M m d k : ℕ) [NeZero M] [NeZero m]
    (hmM : m ∣ M) (hmd : m ∣ d) (hkm : k.Coprime m)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (sigmaM : cyclotomicField M ≃ₐ[ℚ] cyclotomicField M)
    (hcomm : ∀ z : cyclotomicField M,
      IntermediateField.inclusion (cyclotomicField_le_closure (NeZero.pos M))
        (sigmaM z) = sigma
        (IntermediateField.inclusion (cyclotomicField_le_closure (NeZero.pos M)) z))
    (hpower : ∀ z : cyclotomicClosure, z ^ d = 1 → sigma z = z ^ k) :
    ZMod.unitsMap hmM (exponentEquiv M sigmaM) = ZMod.unitOfCoprime k hkm := by
  let eta : cyclotomicField m := IsCyclotomicExtension.zeta m ℚ (cyclotomicField m)
  have heta : IsPrimitiveRoot eta m := IsCyclotomicExtension.zeta_spec m ℚ (cyclotomicField m)
  let xi : cyclotomicField M := IntermediateField.inclusion (cyclotomicField_le_of_dvd hmM) eta
  have hxi : IsPrimitiveRoot xi m :=
    heta.map_of_injective (f := IntermediateField.inclusion (cyclotomicField_le_of_dvd hmM))
      (IntermediateField.inclusion _).injective
  have hxim : xi ^ M = 1 := (hxi.pow_eq_one_iff_dvd M).mpr hmM
  obtain ⟨c, _, hc⟩ :=
    (IsCyclotomicExtension.zeta_spec M ℚ (cyclotomicField M)).eq_pow_of_pow_eq_one hxim
  have hred : ZMod.unitsMap hmM (exponentEquiv M sigmaM) = hxi.autToPow ℚ sigmaM :=
    CyclotomicNormUnit.autToPow_power hmM
      (IsCyclotomicExtension.zeta_spec M ℚ (cyclotomicField M)) hxi c hc.symm sigmaM
  have hxi_action : sigmaM xi = xi ^ k := by
    apply (IntermediateField.inclusion
      (cyclotomicField_le_closure (NeZero.pos M))).injective
    rw [map_pow]
    apply (hcomm xi).trans
    apply hpower
    rw [← map_pow, (hxi.pow_eq_one_iff_dvd d).mpr hmd, map_one]
  rw [hred]
  apply Units.ext
  rw [ZMod.coe_unitOfCoprime]
  conv_lhs => rw [← ZMod.natCast_zmod_val (hxi.autToPow ℚ sigmaM : ZMod m)]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  have hmod := (hxi.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq.mp
    ((hxi.autToPow_spec ℚ sigmaM).trans hxi_action)
  simpa only [← hxi.eq_orderOf] using hmod

/-- Original Step3 can set d=orderOf h. Both the global residual b and
the finite residue character bm are the same outputs used before k. -/
theorem original_global_residue_action
    (a n m d k : ℕ) [NeZero n] [NeZero m]
    (hmn : m ∣ n) (hmd : m ∣ d) (hkm : k.Coprime m)
    (bE : (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup →*
      cyclotomicClosureˣ)
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hfactor : bE.comp (restriction (cyclotomicField 3) (cyclotomicField (3 ^ (a + 1) * n))
      (cyclotomicField_le_of_dvd
        (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))
      (cyclotomicField_le_closure (NeZero.pos (3 ^ (a + 1) * n)))) = b)
    (bm : (ZMod m)ˣ →* cyclotomicClosureˣ)
    (hfinite : ∀ sigma, bE sigma = bm
      (ZMod.unitsMap (dvd_mul_of_dvd_right hmn (3 ^ (a + 1)))
        (exponentEquiv (3 ^ (a + 1) * n) sigma.val)))
    (sigma : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup)
    (hpower : ∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z ^ k) :
    b sigma = bm (ZMod.unitOfCoprime k hkm) := by
  let pi := restriction (cyclotomicField 3) (cyclotomicField (3 ^ (a + 1) * n))
    (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))
    (cyclotomicField_le_closure (NeZero.pos (3 ^ (a + 1) * n)))
  have hb : b sigma = bE (pi sigma) := (DFunLike.congr_fun hfactor sigma).symm
  rw [hb, hfinite]
  apply congrArg bm
  exact original_exponent_reduction_of_power (3 ^ (a + 1) * n) m d k
    (dvd_mul_of_dvd_right hmn (3 ^ (a + 1))) hmd hkm sigma.val (pi sigma).val
    (restriction_commutes (cyclotomicField 3) (cyclotomicField (3 ^ (a + 1) * n))
      (cyclotomicField_le_of_dvd
        (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))
      (cyclotomicField_le_closure (NeZero.pos (3 ^ (a + 1) * n))) sigma) hpower

end Feit.E8CubicOriginalGlobalResidueActionR51
