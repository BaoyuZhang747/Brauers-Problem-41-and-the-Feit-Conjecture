import Feit.F4EqualIsolatedArithmeticR34
import Feit.F4EqualWeylCentralizerR34

/-! The original equal-F4 coefficient and Jordan-label comparison.
The general torus scalar-product identity is input; the norm3 and signs
come from the actual Weyl computation and retained native arithmetic. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualOriginalCoefficientsR35
open F4EqualOriginalPeriodR34 F4EqualWeylCentralizerR34
open F4EqualIsolatedArithmeticR34 G2IsolatedJordanAdapterR30 G2SplitJordanRationalityR31

/-- The same actual torus gives absolute coefficient one for every label. -/
theorem original_coefficients_pm_one {W J : Type*} [Group W]
    (e : W ≃* Equiv.Perm (Fin 3)) (w : W) (hw : orderOf w = 3)
    (f : ℕ) (hf : 0 < f) (c d : Fin 3 → ℤ)
    (hc : ∑ i, (c i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({w ^ cofactor f} : Set W)) : ℤ))
    (hd : ∑ i, (d i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({(w⁻¹) ^ cofactor f} : Set W)) : ℤ))
    (ec ed s : ℤ) (hec : ec ^ 2 = 1) (hed : ed ^ 2 = 1) (hs : s ^ 2 = 1)
    (hc0 : c 0 = 1) (hc2 : c 2 = ec) (hd0 : d 0 = 1) (hd2 : d 2 = ed)
    (labels : J ≃ Fin 3 × Fin 3) (coefficient : J → ℤ)
    (hcomparison : ∀ chi, coefficient chi = s * (c (labels chi).1 * d (labels chi).2)) :
    ∀ chi, coefficient chi = 1 ∨ coefficient chi = -1 := by
  obtain ⟨hleft, hright⟩ := original_pair_centralizer_cards e w hw f hf
  have hcnorm : ∑ i, (c i) ^ 2 = 3 := by simpa only [hleft, Nat.cast_ofNat] using hc
  have hdnorm : ∑ i, (d i) ^ 2 = 3 := by simpa only [hright, Nat.cast_ofNat] using hd
  intro chi
  have hp := pair_coefficients_pm_one c d hcnorm (by simp only [hc0, one_pow])
    (by simpa only [hc2] using hec) hdnorm (by simp only [hd0, one_pow])
    (by simpa only [hd2] using hed) (labels chi).1 (labels chi).2
  rw [hcomparison]
  rcases sq_eq_one_iff.mp hs with hs | hs <;> rcases hp with hp | hp <;> simp [hs, hp]

/-- The same positive Jordan index forces the split equal label to agree. -/
theorem original_split_diagonal_label {J : Type*}
    (q : ℕ) (hq : 2 ≤ q) (index : ℕ) (hindex : 0 < index)
    (degree : J → ℕ) (first second : J ≃ Fin 3 × Fin 3)
    (hfirst : ∀ chi, degree chi =
      index * (splitDegree q (first chi).1 * splitDegree q (first chi).2))
    (hsecond : ∀ chi, degree chi =
      index * (splitDegree q (second chi).1 * splitDegree q (second chi).2))
    (chi : J) (i : Fin 3) (hi : first chi = (i, i)) : second chi = (i, i) := by
  have he := Nat.eq_of_mul_eq_mul_left hindex ((hsecond chi).symm.trans (hfirst chi))
  rw [hi] at he
  obtain ⟨hleft, hright⟩ := split_diagonal_degree_unique q hq
    (second chi).1 (second chi).2 i he
  exact Prod.ext hleft hright

/-- The same positive Jordan index forces the unitary equal label to agree. -/
theorem original_unitary_diagonal_label {J : Type*}
    (q : ℕ) (hq : 2 ≤ q) (index : ℕ) (hindex : 0 < index)
    (degree : J → ℕ) (first second : J ≃ Fin 3 × Fin 3)
    (hfirst : ∀ chi, degree chi =
      index * (unitaryDegree q (first chi).1 * unitaryDegree q (first chi).2))
    (hsecond : ∀ chi, degree chi =
      index * (unitaryDegree q (second chi).1 * unitaryDegree q (second chi).2))
    (chi : J) (i : Fin 3) (hi : first chi = (i, i)) : second chi = (i, i) := by
  have he := Nat.eq_of_mul_eq_mul_left hindex ((hsecond chi).symm.trans (hfirst chi))
  rw [hi] at he
  obtain ⟨hleft, hright⟩ := unitary_diagonal_degree_unique q hq
    (second chi).1 (second chi).2 i he
  exact Prod.ext hleft hright

end Feit.F4EqualOriginalCoefficientsR35
