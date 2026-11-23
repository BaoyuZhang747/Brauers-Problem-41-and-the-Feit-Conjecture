import Feit.CyclotomicGalois
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The odd-order root difference generates the same actual rational field
as the root. The proof uses its proved Galois stabilizer, including order one.
This is the field step in the manuscript's comparison with Thiel's model. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Thiel

theorem sub_inv_injective_on_odd_roots {E : Type*} [Field E] [CharZero E]
    {n : ℕ} (hn : Odd n) {x y : E} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (he : x - x⁻¹ = y - y⁻¹) : x = y := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hn.pos.ne'] at hx
    exact zero_ne_one hx
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hn.pos.ne'] at hy
    exact zero_ne_one hy
  have hfactor : (x - y) * (x * y + 1) = 0 := by
    calc
      _ = ((x - x⁻¹) - (y - y⁻¹)) * (x * y) := by
        field_simp [hx0, hy0]
        <;> ring
      _ = 0 := by rw [he, sub_self, zero_mul]
  rcases mul_eq_zero.mp hfactor with h | h
  · exact sub_eq_zero.mp h
  · have hp : (x * y) ^ n = 1 := by rw [mul_pow, hx, hy, one_mul]
    have hxy : x * y = -1 := eq_neg_of_add_eq_zero_left h
    rw [hxy, hn.neg_one_pow] at hp
    norm_num at hp

section FiniteGalois
variable {K E : Type*} [Field K] [Field E] [CharZero E]
  [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

theorem finiteGalois_adjoin_sub_inv_eq {n : ℕ} (hn : Odd n) {x : E} (hx : x ^ n = 1) :
    IntermediateField.adjoin K {x - x⁻¹} = IntermediateField.adjoin K {x} := by
  have hgen (σ : E ≃ₐ[K] E) (z : E) :
      σ ∈ (IntermediateField.adjoin K {z}).fixingSubgroup ↔ σ z = z := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    simpa only [Set.mem_singleton_iff, forall_eq, AlgEquiv.smul_def] using
      (IntermediateField.forall_mem_adjoin_smul_eq_self_iff
        (F := K) (E := E) (S := {z}) (M := E ≃ₐ[K] E) σ)
  have hfix : (IntermediateField.adjoin K {x - x⁻¹}).fixingSubgroup =
      (IntermediateField.adjoin K {x}).fixingSubgroup := by
    ext σ
    rw [hgen, hgen]
    constructor
    · intro h
      apply sub_inv_injective_on_odd_roots hn (x := σ x) (y := x)
        (by rw [← map_pow, hx, map_one]) hx
      simpa only [map_sub, map_inv₀] using h
    · intro h
      simp only [map_sub, map_inv₀, h]
  calc
    _ = IntermediateField.fixedField (IntermediateField.adjoin K {x - x⁻¹}).fixingSubgroup :=
      (IsGalois.fixedField_fixingSubgroup _).symm
    _ = IntermediateField.fixedField (IntermediateField.adjoin K {x}).fixingSubgroup :=
      congrArg IntermediateField.fixedField hfix
    _ = _ := IsGalois.fixedField_fixingSubgroup _

end FiniteGalois

theorem adjoin_sub_inv_eq {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z ^ n = 1) :
    IntermediateField.adjoin ℚ {z - z⁻¹} = IntermediateField.adjoin ℚ {z} := by
  letI : NeZero n := ⟨hn.pos.ne'⟩
  letI : IsGalois ℚ (cyclotomicField n) := cyclotomicField_isGalois n
  let x : cyclotomicField n := ⟨z, mem_cyclotomicField_of_pow_eq_one hz⟩
  have hx : x ^ n = 1 := Subtype.ext hz
  have he := finiteGalois_adjoin_sub_inv_eq (K := ℚ) (E := cyclotomicField n) hn hx
  calc
    _ = IntermediateField.lift (IntermediateField.adjoin ℚ {x - x⁻¹}) :=
      (IntermediateField.lift_adjoin_simple ℚ (cyclotomicField n) (x - x⁻¹)).symm
    _ = IntermediateField.lift (IntermediateField.adjoin ℚ {x}) :=
      congrArg (fun L : IntermediateField ℚ (cyclotomicField n) =>
        IntermediateField.lift (F := cyclotomicField n) L) he
    _ = _ := IntermediateField.lift_adjoin_simple ℚ (cyclotomicField n) x

theorem primitive_difference_field {n : ℕ} (hn : Odd n) {z : ℂ}
    (hz : IsPrimitiveRoot z n) :
    IntermediateField.adjoin ℚ {z - z⁻¹} = cyclotomicField n :=
  (adjoin_sub_inv_eq hn hz.pow_eq_one).trans
    (cyclotomicField_eq_adjoin_primitiveRoot hn.pos hz).symm

theorem adjoin_rat_mul_eq (r : ℚ) (hr : r ≠ 0) (z : ℂ) :
    IntermediateField.adjoin ℚ {(r : ℂ) * z} = IntermediateField.adjoin ℚ {z} := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    have hw' : w = (r : ℂ) * z := by simpa only [Set.mem_singleton_iff] using hw
    subst w
    exact (IntermediateField.adjoin ℚ {z}).mul_mem
      ((IntermediateField.adjoin ℚ {z}).algebraMap_mem r)
      (IntermediateField.subset_adjoin ℚ {z} (Set.mem_singleton z))
  · apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    have hw' : w = z := by simpa only [Set.mem_singleton_iff] using hw
    subst w
    change z ∈ IntermediateField.adjoin ℚ {(r : ℂ) * z}
    have h := (IntermediateField.adjoin ℚ {(r : ℂ) * z}).mul_mem
      ((IntermediateField.adjoin ℚ {(r : ℂ) * z}).inv_mem
        ((IntermediateField.adjoin ℚ {(r : ℂ) * z}).algebraMap_mem r))
      (IntermediateField.subset_adjoin ℚ {(r : ℂ) * z} (Set.mem_singleton _))
    change (r : ℂ)⁻¹ * ((r : ℂ) * z) ∈ _ at h
    have hrC : (r : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hr
    rw [inv_mul_cancel_left₀ hrC] at h
    exact h

theorem primitive_scaled_difference_field {n : ℕ} (hn : Odd n) {z : ℂ}
    (hz : IsPrimitiveRoot z n) (r : ℚ) (hr : r ≠ 0) :
    IntermediateField.adjoin ℚ {(r : ℂ) * (z - z⁻¹)} = cyclotomicField n :=
  (adjoin_rat_mul_eq r hr _).trans (primitive_difference_field hn hz)

theorem order_one_difference (z : ℂ) (hz : z ^ (1 : ℕ) = 1) : z - z⁻¹ = 0 := by
  have h : z = 1 := by simpa only [pow_one] using hz
  simp only [h, inv_one, sub_self]

theorem primitive_difference_ne_zero {n : ℕ} (hn : Odd n) (hlt : 1 < n)
    {z : ℂ} (hz : IsPrimitiveRoot z n) : z - z⁻¹ ≠ 0 := by
  intro h
  apply hz.ne_one hlt
  apply sub_inv_injective_on_odd_roots hn hz.pow_eq_one (one_pow n)
  simpa only [inv_one, sub_self] using h

end Feit.ConductorWidth.Thiel
