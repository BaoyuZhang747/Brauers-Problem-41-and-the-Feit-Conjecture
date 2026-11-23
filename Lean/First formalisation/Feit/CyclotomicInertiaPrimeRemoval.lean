import Feit.CyclotomicInertiaFixedField
import Feit.CyclotomicGalois

/-! Transport the actual cyclotomic inertia fixed field to the literal complex
cyclotomic fields. An intermediate field fixed by this inertia therefore loses
the entire p-primary factor of the ambient index. -/

noncomputable section
namespace Feit.CyclotomicInertia
open NumberField IsCyclotomicExtension

variable (n : ℕ) [NeZero n] (E : IntermediateField ℚ ℂ) [NumberField E]
  [IsCyclotomicExtension {n} ℚ E]
  (p : ℕ) [Fact (Nat.Prime p)] (P : Ideal (𝓞 E)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

set_option backward.isDefEq.respectTransparency false in
theorem fixedField_map_eq_cyclotomicField {k m : ℕ} [NeZero m]
    (hn : n = p ^ (k + 1) * m) (hm : ¬ p ∣ m) :
    (IntermediateField.fixedField (P.inertia Gal(E/ℚ))).map E.val = cyclotomicField m := by
  have hmn : m ∣ n := by rw [hn]; exact dvd_mul_left _ _
  have hζ : IsPrimitiveRoot (zeta n ℚ E ^ (n / m)) m :=
    IsPrimitiveRoot.pow (NeZero.pos n) (zeta_spec n ℚ E) (Nat.div_mul_cancel hmn).symm
  rw [fixedField_eq_prime_to_adjoin n E p P hn hm, IntermediateField.adjoin_map,
    Set.image_singleton]
  exact (cyclotomicField_eq_adjoin_primitiveRoot (NeZero.pos m)
    (hζ.map_of_injective E.val.injective)).symm

set_option backward.isDefEq.respectTransparency false in
theorem le_cyclotomicField_of_inertia_fixes {k m : ℕ} [NeZero m]
    (hn : n = p ^ (k + 1) * m) (hm : ¬ p ∣ m)
    (F : IntermediateField ℚ ℂ) (hFE : F ≤ E)
    (hfix : P.inertia Gal(E/ℚ) ≤ (IntermediateField.restrict hFE).fixingSubgroup) :
    F ≤ cyclotomicField m := by
  letI : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  have hle := IntermediateField.fixedField_antitone hfix
  rw [IsGalois.fixedField_fixingSubgroup] at hle
  have hmap := IntermediateField.map_mono (f := E.val) hle
  have hF : (IntermediateField.restrict hFE).map E.val = F :=
    IntermediateField.lift_restrict hFE
  rwa [hF, fixedField_map_eq_cyclotomicField n E p P hn hm] at hmap

end Feit.CyclotomicInertia
