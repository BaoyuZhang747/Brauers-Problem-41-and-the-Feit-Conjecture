import Feit.ConductorWidthCoprimeProduct
import Feit.ConductorWidthOddCyclotomic
import Feit.ConductorWidthThielDifference

/-! # The full-conductor product in the Thiel construction

For pairwise coprime odd indices greater than one, the product of the actual
primitive-root differences has the full product conductor. The factor fields,
their conductors, and nonvanishing are all proved, not supplied as outcome
premises. Distinct odd prime-power indices are a particular instance.
-/

noncomputable section

namespace Feit.ConductorWidth.Thiel

theorem primitive_difference_conductor {n : ℕ} (hn : Odd n) {z : ℂ}
    (hz : IsPrimitiveRoot z n) :
    conductor (IntermediateField.adjoin ℚ {z - z⁻¹}) = n := by
  rw [primitive_difference_field hn hz]
  exact conductor_cyclotomic_of_odd hn

theorem primitive_difference_product_ne_zero {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (z : ι → ℂ)
    (hn : ∀ i ∈ s, Odd (n i)) (hlt : ∀ i ∈ s, 1 < n i)
    (hz : ∀ i ∈ s, IsPrimitiveRoot (z i) (n i)) :
    (∏ i ∈ s, (z i - (z i)⁻¹)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi =>
    primitive_difference_ne_zero (hn i hi) (hlt i hi) (hz i hi)

theorem primitive_difference_product_conductor {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (z : ι → ℂ)
    (hn : ∀ i ∈ s, Odd (n i)) (hlt : ∀ i ∈ s, 1 < n i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (n i) (n j))
    (hz : ∀ i ∈ s, IsPrimitiveRoot (z i) (n i)) :
    conductor (IntermediateField.adjoin ℚ {∏ i ∈ s, (z i - (z i)⁻¹)}) =
      ∏ i ∈ s, n i := by
  apply ConductorWidthCoprimeProduct.conductor_adjoin_product s n
    (fun i => z i - (z i)⁻¹) (fun i hi => (hn i hi).pos) hcop
  · intro i hi
    have hmem := mem_cyclotomicField_of_pow_eq_one (hz i hi).pow_eq_one
    exact (cyclotomicField (n i)).sub_mem hmem ((cyclotomicField (n i)).inv_mem hmem)
  · intro i hi
    exact primitive_difference_conductor (hn i hi) (hz i hi)
  · intro i hi
    exact primitive_difference_ne_zero (hn i hi) (hlt i hi) (hz i hi)

theorem primitive_scaled_product_conductor {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (z : ι → ℂ)
    (hn : ∀ i ∈ s, Odd (n i)) (hlt : ∀ i ∈ s, 1 < n i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (n i) (n j))
    (hz : ∀ i ∈ s, IsPrimitiveRoot (z i) (n i)) (r : ℚ) (hr : r ≠ 0) :
    conductor (IntermediateField.adjoin ℚ {(r : ℂ) *
      ∏ i ∈ s, (z i - (z i)⁻¹)}) = ∏ i ∈ s, n i := by
  rw [adjoin_rat_mul_eq r hr]
  exact primitive_difference_product_conductor s n z hn hlt hcop hz

end Feit.ConductorWidth.Thiel
