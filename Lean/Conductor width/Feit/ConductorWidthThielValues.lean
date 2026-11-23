import Feit.ConductorWidthThielFourier
import Feit.ConductorWidthThielProduct
import Feit.ConductorWidthBasic

/-! The special values of the original Thiel character. The supported
exponent is exactly m/n_i; the full-sign value has conductor m. -/

noncomputable section
open scoped Classical BigOperators Function
namespace Feit.ConductorWidth.Thiel
open Monomial

variable {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)
    (hcop : Pairwise (Nat.Coprime on n)) [NeZero (∏ i, n i)]
    (hpp : ∀ i, IsPrimePow (n i)) (hodd : ∀ i, Odd (n i))

theorem fourier_supported (i : I) :
    fourier (∏ j, n j) (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j))
      (coordinateSign n hcop hpp hodd i) =
    (2 : ℂ) ^ (Fintype.card I - 1) *
      (localPhase n hcop (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j)) i -
        (localPhase n hcop (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j)) i)⁻¹) := by
  have hf := fourier_factor n hcop hpp hodd
    (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j)) {i}
  simp only [coordinateProductSign, Finset.prod_singleton] at hf
  rw [hf, ← Finset.prod_erase_mul (s := Finset.univ)
    (fun j => localPhase n hcop (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j)) j +
      (if j ∈ ({i} : Finset I) then (-1 : ℂ) else 1) *
        (localPhase n hcop (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j)) j)⁻¹)
    (Finset.mem_univ i)]
  have hp : (∏ j ∈ Finset.univ.erase i,
      (localPhase n hcop (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j)) j +
       (if j ∈ ({i} : Finset I) then (-1 : ℂ) else 1) *
        (localPhase n hcop (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j)) j)⁻¹)) =
      (2 : ℂ) ^ (Fintype.card I - 1) := by
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, (2 : ℂ) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        rw [localPhase_supported_other n hcop hpp i j hji]
        norm_num [hji]
      _ = _ := by simp
  rw [hp]
  simp [sub_eq_add_neg]

def coordinateElement (i : I) : group (∏ j, n j) :=
  value (∏ j, n j) (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j))
    (coordinateSign n hcop hpp hodd i)

theorem coordinate_value_field (i : I) :
    valueField (ordinary (∏ j, n j)).character (coordinateElement n hcop hpp hodd i) =
      cyclotomicField (n i) := by
  change IntermediateField.adjoin ℚ {(ordinary (∏ j, n j)).character
    (value (∏ j, n j) _ _)} = _
  rw [ordinary_value, fourier_supported n hcop hpp hodd i]
  simpa only [Rat.cast_pow, Rat.cast_ofNat] using
    primitive_scaled_difference_field (hodd i)
      (localPhase_supported_primitive n hcop hpp i)
      ((2 : ℚ) ^ (Fintype.card I - 1)) (pow_ne_zero _ (by norm_num))

def fullSignElement : group (∏ j, n j) :=
  value (∏ j, n j) 1 (coordinateProductSign n hcop hpp hodd Finset.univ)

theorem full_sign_value :
    (ordinary (∏ j, n j)).character (fullSignElement n hcop hpp hodd) =
      ∏ i, (localPhase n hcop 1 i - (localPhase n hcop 1 i)⁻¹) := by
  rw [fullSignElement, ordinary_value, fourier_factor]
  simp only [Finset.mem_univ, if_true, neg_one_mul, sub_eq_add_neg]

theorem full_sign_value_conductor :
    conductor (valueField (ordinary (∏ j, n j)).character
      (fullSignElement n hcop hpp hodd)) = ∏ j, n j := by
  change conductor (IntermediateField.adjoin ℚ {_}) = _
  rw [full_sign_value]
  apply primitive_difference_product_conductor Finset.univ n (localPhase n hcop 1)
  · intro i _; exact hodd i
  · intro i _; exact (hpp i).one_lt
  · intro i _ j _ hij; exact hcop hij
  · intro i _; exact localPhase_one_primitive n hcop (fun j => (hpp j).ne_zero) i

end Feit.ConductorWidth.Thiel
