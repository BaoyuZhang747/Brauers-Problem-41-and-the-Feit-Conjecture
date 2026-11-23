import Feit.ConductorWidthThielCRT

/-! Actual CRT residues, independent coordinate involutions, and the
supported exponents m/n_i needed for Thiel's special Fourier values. -/

noncomputable section
open scoped Classical BigOperators Function
namespace Feit.ConductorWidth.Thiel
open Monomial

variable {I : Type*} [Fintype I] (n : I → ℕ)
    (hcop : Pairwise (Nat.Coprime on n))
    (hpp : ∀ i, IsPrimePow (n i)) (hodd : ∀ i, Odd (n i))

include hcop hpp hodd in
theorem inversionGroup_card : Nat.card (twoTorsion (ZMod (∏ i, n i))ˣ) =
    2 ^ Fintype.card I := by
  rw [inversionCRT_card n hcop hpp hodd, Nat.card_fun, Complex.card_rootsOfUnity,
    Nat.card_eq_fintype_card]

theorem coordinate_reduction (i : I) (a : twoTorsion (ZMod (∏ j, n j))ˣ) :
    reduceUnit (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) a.val =
      if coordinateSign n hcop hpp hodd i a = 1 then 1 else -1 := by
  let r := reduceUnit (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) a.val
  have hr : r ^ 2 = 1 := by
    change (reduceUnit _ a.val) ^ 2 = 1
    rw [← map_pow, a.property, map_one]
  by_cases hs : coordinateSign n hcop hpp hodd i a = 1
  · rw [if_pos hs]
    exact (coordinateSign_eq_one_iff n hcop hpp hodd i a).mp hs
  · rw [if_neg hs]
    exact (unit_square_eq_one_cases (hpp i) (hodd i) r hr).resolve_left
      (fun he => hs ((coordinateSign_eq_one_iff n hcop hpp hodd i a).mpr he))

theorem inversionCRT_symm_reduce (s : I → QuadraticSigns) (i : I) :
    reduceUnit (Finset.dvd_prod_of_mem n (Finset.mem_univ i))
      ((inversionCRT n hcop hpp hodd).symm s).val =
        if s i = 1 then 1 else -1 := by
  rw [coordinate_reduction n hcop hpp hodd]
  change (if inversionCRT n hcop hpp hodd ((inversionCRT n hcop hpp hodd).symm s) i = 1
    then (1 : (ZMod (n i))ˣ) else -1) = _
  rw [MulEquiv.apply_symm_apply]

theorem coordinateInvolution_reduce (i j : I) :
    reduceUnit (Finset.dvd_prod_of_mem n (Finset.mem_univ j))
      (coordinateInvolution n hcop hpp hodd i).val =
        if j = i then -1 else 1 := by
  rw [coordinate_reduction n hcop hpp hodd, coordinateInvolution_sign]
  by_cases hji : j = i <;> simp [hji, negativeSign_ne_one]

include hpp in
theorem supportedExponent_eq_erase (i : I) :
    (∏ j, n j) / n i = ∏ j ∈ Finset.univ.erase i, n j := by
  have hi : n i ≠ 0 := (hpp i).ne_zero
  have hm := Finset.prod_erase_mul (s := Finset.univ) n (Finset.mem_univ i)
  rw [← hm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hi)]

include hcop hpp in
theorem supportedExponent_coprime (i : I) :
    Nat.Coprime ((∏ j, n j) / n i) (n i) := by
  rw [supportedExponent_eq_erase n hpp i]
  apply Nat.coprime_prod_left_iff.mpr
  intro j hj
  exact hcop (Finset.mem_erase.mp hj).1

include hpp in
theorem other_coordinate_dvd_supportedExponent (i j : I) (hji : j ≠ i) :
    n j ∣ (∏ k, n k) / n i := by
  rw [supportedExponent_eq_erase n hpp i]
  exact Finset.dvd_prod_of_mem n (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

include hpp in
theorem supportedExponent_other_zero (i j : I) (hji : j ≠ i) :
    (((∏ k, n k) / n i : ℕ) : ZMod (n j)) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (other_coordinate_dvd_supportedExponent n hpp i j hji)

end Feit.ConductorWidth.Thiel
