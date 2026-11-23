import Feit.E8CubicOriginalPureFourR51
import Feit.CyclotomicNormRoots

/-! Literal finite Galois coordinates over Fc. Fixing Q(zeta3) is proved
equivalent to reduction of the same cyclotomic exponent to one modulo3.
The relative group is not replaced by an unrelated abstract unit group. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalRelativeUnitsR51
open FiniteCyclotomicExponentTests

theorem original_relative_exponent_iff (m : ℕ) [NeZero m] (h3 : 3 ∣ m)
    (sigma : cyclotomicField m ≃ₐ[ℚ] cyclotomicField m) :
    sigma ∈ (IntermediateField.restrict (cyclotomicField_le_of_dvd h3)).fixingSubgroup ↔
      ZMod.unitsMap h3 (exponentEquiv m sigma) = 1 := by
  let eta : cyclotomicField 3 := IsCyclotomicExtension.zeta 3 ℚ (cyclotomicField 3)
  have heta : IsPrimitiveRoot eta 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (cyclotomicField 3)
  let xi : cyclotomicField m := IntermediateField.inclusion (cyclotomicField_le_of_dvd h3) eta
  have hxi : IsPrimitiveRoot xi 3 :=
    heta.map_of_injective (f := IntermediateField.inclusion (cyclotomicField_le_of_dvd h3))
      (IntermediateField.inclusion _).injective
  have hrelative : IntermediateField.restrict (cyclotomicField_le_of_dvd h3) =
      IntermediateField.adjoin ℚ {xi} := by
    apply IntermediateField.lift_injective (cyclotomicField m)
    rw [IntermediateField.lift_restrict, IntermediateField.lift_adjoin_simple]
    exact cyclotomicField_eq_adjoin_primitiveRoot (by decide)
      (hxi.map_of_injective (f := (cyclotomicField m).subtype) Subtype.val_injective)
  have hfix : sigma ∈ (IntermediateField.restrict (cyclotomicField_le_of_dvd h3)).fixingSubgroup ↔
      sigma xi = xi := by
    rw [IntermediateField.mem_fixingSubgroup_iff, hrelative]
    simpa only [AlgEquiv.smul_def, Set.mem_singleton_iff, forall_eq] using
      (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ sigma
        (S := ({xi} : Set (cyclotomicField m))))
  have hxim : xi ^ m = 1 := (hxi.pow_eq_one_iff_dvd m).mpr h3
  obtain ⟨c, _, hc⟩ :=
    (IsCyclotomicExtension.zeta_spec m ℚ (cyclotomicField m)).eq_pow_of_pow_eq_one hxim
  have hred : ZMod.unitsMap h3 (exponentEquiv m sigma) = hxi.autToPow ℚ sigma :=
    CyclotomicNormUnit.autToPow_power h3
      (IsCyclotomicExtension.zeta_spec m ℚ (cyclotomicField m)) hxi c hc.symm sigma
  rw [hfix, hred]
  constructor
  · intro h
    apply Units.ext
    apply ZMod.val_injective
    have he : (hxi.autToPow ℚ sigma : ZMod 3).val = 1 := by
      apply hxi.pow_inj (ZMod.val_lt _) (by decide)
      rw [hxi.autToPow_spec ℚ sigma, h, pow_one]
    simpa only [Units.val_one, ZMod.val_one] using he
  · intro h
    rw [← hxi.autToPow_spec ℚ sigma, h]
    norm_num only [Units.val_one, ZMod.val_one, pow_one]

def originalRelativeExponentEquiv (m : ℕ) [NeZero m] (h3 : 3 ∣ m) :
    (IntermediateField.restrict (cyclotomicField_le_of_dvd h3)).fixingSubgroup ≃*
      (ZMod.unitsMap h3).ker where
  toFun sigma := ⟨exponentEquiv m sigma.val,
    (original_relative_exponent_iff m h3 sigma.val).mp sigma.property⟩
  invFun u := ⟨automorphism m u.val,
    (original_relative_exponent_iff m h3 _).mpr (by
      rw [show exponentEquiv m (automorphism m u.val) = u.val from
        (exponentEquiv m).apply_symm_apply u.val]
      exact u.property)⟩
  left_inv sigma := Subtype.ext ((exponentEquiv m).symm_apply_apply sigma.val)
  right_inv u := Subtype.ext ((exponentEquiv m).apply_symm_apply u.val)
  map_mul' sigma tau := Subtype.ext ((exponentEquiv m).map_mul sigma.val tau.val)

theorem originalRelativeExponentEquiv_apply (m : ℕ) [NeZero m] (h3 : 3 ∣ m)
    (sigma : (IntermediateField.restrict (cyclotomicField_le_of_dvd h3)).fixingSubgroup) :
    (originalRelativeExponentEquiv m h3 sigma).val = exponentEquiv m sigma.val := rfl

end Feit.E8CubicOriginalRelativeUnitsR51
