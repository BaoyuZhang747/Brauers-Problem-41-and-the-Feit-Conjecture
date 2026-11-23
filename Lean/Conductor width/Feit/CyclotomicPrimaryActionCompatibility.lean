import Feit.CyclotomicPrimaryAction
import Mathlib.Data.ZMod.Units

/-! Compatibility of the genuine exponent action with a primary root power,
and its source-shaped specialization under exclusion of primitive roots. -/

noncomputable section
namespace Feit.CyclotomicPrimaryAction

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Taking a primitive root power reduces the same coefficient exponent
action; the primary actions are not independently supplied homomorphisms. -/
theorem action_power_compatibility (K : IntermediateField F E)
    {m n : ℕ} [NeZero m] [NeZero n] (hnm : n ∣ m)
    {ζ η : E} (hζ : IsPrimitiveRoot ζ m) (hη : IsPrimitiveRoot η n)
    (c : ℕ) (he : η = ζ ^ c) :
    (ZMod.unitsMap hnm).comp (action K hζ) = action K hη := by
  ext σ
  change (ZMod.unitsMap hnm (action K hζ σ) : ZMod n) = (action K hη σ : ZMod n)
  rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  conv_rhs => rw [← ZMod.natCast_zmod_val (action K hη σ : ZMod n)]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  have hpowers : η ^ (action K hζ σ : ZMod m).val =
      η ^ (action K hη σ : ZMod n).val := by
    calc
    η ^ (action K hζ σ : ZMod m).val = σ.val η := by
      rw [he, map_pow, action_spec K hζ, pow_right_comm]
    _ = η ^ (action K hη σ : ZMod n).val := action_spec K hη σ
  have hmod := (hη.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.mp hpowers
  simpa only [← hη.eq_orderOf] using hmod

/-- The displayed power of a primitive primary root has order exactly p. -/
theorem primitive_prime_power {p b : ℕ} (hp : p.Prime) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (p ^ (b + 1))) : IsPrimitiveRoot (ζ ^ (p ^ b)) p := by
  have h := hζ.pow_of_dvd (pow_ne_zero b hp.ne_zero) (pow_dvd_pow p (by omega : b ≤ b + 1))
  simpa only [pow_succ, Nat.mul_div_cancel_left p (pow_pos hp.pos b)] using h

variable [FiniteDimensional F E] [IsGalois F E]

/-- The root-exclusion hypothesis of the manuscript yields the primary unit
condition required by the scalar-cocycle calculation. -/
theorem exists_unit_action_of_no_primitive_root {p b : ℕ} (hp : p.Prime)
    (K : IntermediateField F E) {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ (b + 1)))
    (hexclude : ∀ x : E, IsPrimitiveRoot x p → x ∉ K) :
    letI : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ∃ σ : K.fixingSubgroup, IsUnit ((action K hζ σ : ZMod (p ^ (b + 1))) - 1) :=
  exists_unit_action_sub_one hp K hζ (hexclude _ (primitive_prime_power hp hζ))

/-- Concrete complex formulation for an actual finite cyclotomic ambient
containing K. Root exclusion is imposed in K itself. -/
theorem exists_cyclotomic_unit_action {p b m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicField m)
    {ζ : cyclotomicField m} (hζ : IsPrimitiveRoot ζ (p ^ (b + 1)))
    (hexclude : ∀ x : ℂ, IsPrimitiveRoot x p → x ∉ K) :
    letI : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ∃ σ : (IntermediateField.restrict hK).fixingSubgroup,
      IsUnit ((action (IntermediateField.restrict hK) hζ σ : ZMod (p ^ (b + 1))) - 1) := by
  let : NeZero m := ⟨hm.ne'⟩
  apply @exists_unit_action_of_no_primitive_root ℚ (cyclotomicField m) _ _ _ _
    (cyclotomicField_isGalois m) p b hp (IntermediateField.restrict hK) ζ hζ
  intro x hx
  exact (IntermediateField.mem_restrict hK x).not.mpr
    (hexclude x (hx.map_of_injective (f := (cyclotomicField m).subtype) Subtype.val_injective))

end Feit.CyclotomicPrimaryAction
