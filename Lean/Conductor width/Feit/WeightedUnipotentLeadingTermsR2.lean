import Feit.WeightedUnipotentSubgroupsR2
import Mathlib.GroupTheory.Commutator.Basic

/-! Product, conjugation, and commutator leading terms for the actual weighted
matrix subgroups. Errors are controlled by filtered multiplication, never by
a full-matrix two-sided-ideal assumption. The commutator coefficient is one
in every characteristic. -/

noncomputable section
namespace Feit.WeightedUnipotentSubgroupsR2

open WeightedMatrixFiltrationR2
open scoped commutatorElement

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem product_error_mem (w : n → ℤ) (a b : ℤ)
    (u v : (Matrix n n K)ˣ)
    (hu : (u : Matrix n n K) - 1 ∈ filtration K w a)
    (hv : (v : Matrix n n K) - 1 ∈ filtration K w b) :
    ((u * v : (Matrix n n K)ˣ) : Matrix n n K) - 1 -
      (((u : Matrix n n K) - 1) + ((v : Matrix n n K) - 1)) ∈
        filtration K w (a + b) := by
  rw [mul_sub_one_identity, add_sub_cancel_left]
  exact mul_mem_filtration w a b _ _ hu hv

theorem coordinate_commutator_identity (u v : (Matrix n n K)ˣ) :
    ((u : Matrix n n K) - 1) * ((v : Matrix n n K) - 1) -
      ((v : Matrix n n K) - 1) * ((u : Matrix n n K) - 1) =
        (u : Matrix n n K) * (v : Matrix n n K) -
          (v : Matrix n n K) * (u : Matrix n n K) := by noncomm_ring

theorem coordinate_commutator_mem (w : n → ℤ) (a b : ℤ)
    (u v : (Matrix n n K)ˣ)
    (hu : (u : Matrix n n K) - 1 ∈ filtration K w a)
    (hv : (v : Matrix n n K) - 1 ∈ filtration K w b) :
    ((u : Matrix n n K) - 1) * ((v : Matrix n n K) - 1) -
      ((v : Matrix n n K) - 1) * ((u : Matrix n n K) - 1) ∈
        filtration K w (a + b) := by
  apply Submodule.sub_mem _ (mul_mem_filtration w a b _ _ hu hv)
  simpa only [add_comm b a] using mul_mem_filtration w b a _ _ hv hu

theorem commutator_sub_one_identity (u v : (Matrix n n K)ˣ) :
    (⁅u, v⁆ : (Matrix n n K)ˣ).val - 1 =
      (((u : Matrix n n K) - 1) * ((v : Matrix n n K) - 1) -
        ((v : Matrix n n K) - 1) * ((u : Matrix n n K) - 1)) *
          (u⁻¹ : (Matrix n n K)ˣ).val * (v⁻¹ : (Matrix n n K)ˣ).val := by
  rw [coordinate_commutator_identity]
  simp [commutatorElement_def, sub_mul, mul_assoc]

/-- The literal coefficient of the leading matrix commutator is one. -/
theorem commutator_error_mem (w : n → ℤ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (u v : (Matrix n n K)ˣ)
    (hu : (u : Matrix n n K) - 1 ∈ filtration K w a)
    (hv : (v : Matrix n n K) - 1 ∈ filtration K w b) :
    (⁅u, v⁆ : (Matrix n n K)ˣ).val - 1 -
      (((u : Matrix n n K) - 1) * ((v : Matrix n n K) - 1) -
        ((v : Matrix n n K) - 1) * ((u : Matrix n n K) - 1)) ∈
      filtration K w (a + b + min a b) := by
  let c : Matrix n n K :=
    ((u : Matrix n n K) - 1) * ((v : Matrix n n K) - 1) -
      ((v : Matrix n n K) - 1) * ((u : Matrix n n K) - 1)
  have hc : c ∈ filtration K w (a + b) := coordinate_commutator_mem w a b u v hu hv
  have hui := inverse_sub_one_mem w a ha u hu
  have hvi := inverse_sub_one_mem w b hb v hv
  rw [commutator_sub_one_identity]
  change c * (u⁻¹ : (Matrix n n K)ˣ).val * (v⁻¹ : (Matrix n n K)ˣ).val - c ∈ _
  have heq : c * (u⁻¹ : (Matrix n n K)ˣ).val * (v⁻¹ : (Matrix n n K)ˣ).val - c =
      c * ((u⁻¹ : (Matrix n n K)ˣ).val - 1) +
      c * ((v⁻¹ : (Matrix n n K)ˣ).val - 1) +
      (c * ((u⁻¹ : (Matrix n n K)ˣ).val - 1)) *
        ((v⁻¹ : (Matrix n n K)ˣ).val - 1) := by noncomm_ring
  rw [heq]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact filtration_antitone w (by omega : a + b + min a b ≤ a + b + a)
        (mul_mem_filtration w (a + b) a _ _ hc hui)
    · exact filtration_antitone w (by omega : a + b + min a b ≤ a + b + b)
        (mul_mem_filtration w (a + b) b _ _ hc hvi)
  · exact filtration_antitone w (by omega : a + b + min a b ≤ a + b + a + b)
      (mul_mem_filtration w (a + b + a) b _ _
        (mul_mem_filtration w (a + b) a _ _ hc hui) hvi)

theorem commutator_sub_one_mem (w : n → ℤ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (u v : (Matrix n n K)ˣ)
    (hu : (u : Matrix n n K) - 1 ∈ filtration K w a)
    (hv : (v : Matrix n n K) - 1 ∈ filtration K w b) :
    (⁅u, v⁆ : (Matrix n n K)ˣ).val - 1 ∈ filtration K w (a + b) := by
  have he := filtration_antitone w (by omega : a + b ≤ a + b + min a b)
    (commutator_error_mem w a b ha hb u v hu hv)
  have hc := coordinate_commutator_mem w a b u v hu hv
  simpa only [sub_add_cancel] using Submodule.add_mem (filtration K w (a + b)) he hc

theorem commutator_mem (w : n → ℤ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (u v : (Matrix n n K)ˣ)
    (hu : u ∈ unitSubgroup K w a ha) (hv : v ∈ unitSubgroup K w b hb) :
    ⁅u, v⁆ ∈ unitSubgroup K w (a + b) (by omega) :=
  commutator_sub_one_mem w a b ha hb u v hu hv

theorem conjugation_difference_identity (u v : (Matrix n n K)ˣ) :
    ((u * v * u⁻¹ : (Matrix n n K)ˣ) : Matrix n n K) - (v : Matrix n n K) =
      (((u : Matrix n n K) - 1) * ((v : Matrix n n K) - 1) -
        ((v : Matrix n n K) - 1) * ((u : Matrix n n K) - 1)) *
          (u⁻¹ : (Matrix n n K)ˣ).val := by
  rw [coordinate_commutator_identity]
  simp [sub_mul, mul_assoc]

theorem conjugation_difference_mem (w : n → ℤ) (a b : ℤ) (ha : 0 < a)
    (u v : (Matrix n n K)ˣ)
    (hu : (u : Matrix n n K) - 1 ∈ filtration K w a)
    (hv : (v : Matrix n n K) - 1 ∈ filtration K w b) :
    ((u * v * u⁻¹ : (Matrix n n K)ˣ) : Matrix n n K) - (v : Matrix n n K) ∈
      filtration K w (a + b) := by
  let c : Matrix n n K :=
    ((u : Matrix n n K) - 1) * ((v : Matrix n n K) - 1) -
      ((v : Matrix n n K) - 1) * ((u : Matrix n n K) - 1)
  have hc : c ∈ filtration K w (a + b) := coordinate_commutator_mem w a b u v hu hv
  rw [conjugation_difference_identity]
  change c * (u⁻¹ : (Matrix n n K)ˣ).val ∈ _
  have heq : c * (u⁻¹ : (Matrix n n K)ˣ).val =
      c + c * ((u⁻¹ : (Matrix n n K)ˣ).val - 1) := by noncomm_ring
  rw [heq]
  apply Submodule.add_mem _ hc
  exact filtration_antitone w (by omega : a + b ≤ a + b + a)
    (mul_mem_filtration w (a + b) a _ _ hc (inverse_sub_one_mem w a ha u hu))

theorem conjugate_mem (w : n → ℤ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (u v : (Matrix n n K)ˣ)
    (hu : u ∈ unitSubgroup K w a ha) (hv : v ∈ unitSubgroup K w b hb) :
    u * v * u⁻¹ ∈ unitSubgroup K w b hb := by
  have he := filtration_antitone w (by omega : b ≤ a + b)
    (conjugation_difference_mem w a b ha u v hu hv)
  change _ ∈ filtration K w b
  simpa only [sub_add_sub_cancel] using Submodule.add_mem (filtration K w b) he hv

/-- Every deeper subgroup is normal in every containing positive subgroup. -/
theorem normal_subgroupOf (w : n → ℤ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) :
    ((unitSubgroup K w b hb).subgroupOf (unitSubgroup K w a ha)).Normal := by
  apply (Subgroup.normal_subgroupOf_iff (unitSubgroup_antitone K w a b ha hb hab)).mpr
  intro v u hv hu
  exact conjugate_mem w a b ha hb u v hu hv

end Feit.WeightedUnipotentSubgroupsR2
