import Feit.PrimePowerUnitGroups
import Feit.ExtensionReturnHom
import Mathlib.Data.ZMod.Units

/-! The actual primary coefficient images are p-groups. The dyadic claim
holds for every coefficient subgroup; the ternary claim uses literal
fixedness of the third roots, not a supplied linear-image hypothesis. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclotomicPrimePowerLinearImage

theorem reduction_eq_one_of_fixed_roots {m d : ℕ} [NeZero m]
    (hd : d ∣ m) (hd0 : d ≠ 0) {ζ : cyclotomicClosure}
    (hζ : IsPrimitiveRoot ζ m) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : cyclotomicClosure, z ^ d = 1 → σ z = z) :
    ZMod.unitsMap hd (hζ.autToPow ℚ σ) = 1 := by
  let η := ζ ^ (m / d)
  have hη : IsPrimitiveRoot η d :=
    IsPrimitiveRoot.pow (Nat.pos_of_ne_zero (NeZero.ne m)) hζ
      (Nat.div_mul_cancel hd).symm
  have hp : η ^ (hζ.autToPow ℚ σ : ZMod m).val = η ^ 1 := by
    calc
      η ^ (hζ.autToPow ℚ σ : ZMod m).val = σ η := by
        dsimp [η]
        rw [map_pow, ← hζ.autToPow_spec ℚ σ, pow_right_comm]
      _ = η := hfix η hη.pow_eq_one
      _ = η ^ 1 := (pow_one η).symm
  have hmod := (hη.isOfFinOrder hd0).pow_eq_pow_iff_modEq.mp hp
  rw [← hη.eq_orderOf] at hmod
  apply Units.ext
  rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  simpa using (ZMod.natCast_eq_natCast_iff _ _ d).mpr hmod

def primaryAction (K : IntermediateField ℚ cyclotomicClosure)
    {m d : ℕ} [NeZero m] (hd : d ∣ m) {ζ : cyclotomicClosure}
    (hζ : IsPrimitiveRoot ζ m) : K.fixingSubgroup →* (ZMod d)ˣ :=
  (ZMod.unitsMap hd).comp ((hζ.autToPow ℚ).comp K.fixingSubgroup.subtype)

theorem dyadic (K : IntermediateField ℚ cyclotomicClosure)
    {m a : ℕ} [NeZero m] (ha : 2 ^ a ∣ m) {ζ : cyclotomicClosure}
    (hζ : IsPrimitiveRoot ζ m) :
    IsPGroup 2 (primaryAction K ha hζ).range :=
  (PrimePowerUnitGroups.dyadic a).to_subgroup _

theorem ternary (K : IntermediateField ℚ cyclotomicClosure)
    (h3 : ∀ z : cyclotomicClosure, z ^ 3 = 1 → z ∈ K)
    {m b : ℕ} [NeZero m] (hb : 3 ^ b ∣ m) {ζ : cyclotomicClosure}
    (hζ : IsPrimitiveRoot ζ m) :
    IsPGroup 3 (primaryAction K hb hζ).range := by
  cases b with
  | zero =>
    letI : Subsingleton (ZMod (3 ^ 0)) := by
      simpa using (inferInstance : Subsingleton (ZMod 1))
    apply IsPGroup.of_card (n := 0)
    simp only [pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
  | succ b =>
    apply PrimePowerUnitGroups.ternary_subgroup b
    rintro ⟨u, σ, rfl⟩
    change ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero b))
      (ZMod.unitsMap hb (hζ.autToPow ℚ σ.val)) = 1
    rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    apply reduction_eq_one_of_fixed_roots _ (by decide : 3 ≠ 0) hζ σ.val
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff K σ.val).mp σ.property z (h3 z hz)

theorem ternary_of_cyclotomic_le (K : IntermediateField ℚ ℂ)
    (hK : K ≤ cyclotomicClosure) (h3 : cyclotomicField 3 ≤ K)
    {m b : ℕ} [NeZero m] (hb : 3 ^ b ∣ m) {ζ : cyclotomicClosure}
    (hζ : IsPrimitiveRoot ζ m) :
    IsPGroup 3 (primaryAction (IntermediateField.restrict hK) hb hζ).range := by
  apply ternary _ _ hb hζ
  intro z hz
  apply (IntermediateField.mem_restrict hK z).mpr
  apply h3
  apply mem_cyclotomicField_of_pow_eq_one
  exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) hz

end Feit.CyclotomicPrimePowerLinearImage
