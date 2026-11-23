import Feit.G2SplitJordanRationalityR31

/-! The native arithmetic in f4_isolated.tex249--273. The norm-three
coefficient argument and diagonal products are deductions. The retained
split/unitary Fin3 degree functions keep the same nine ordered labels. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualIsolatedArithmeticR34
open G2IsolatedJordanAdapterR30 G2SplitJordanRationalityR31

/-- The two published end coefficients and norm3 force all three signs. -/
theorem factor_coefficients_pm_one (c : Fin 3 → ℤ)
    (hnorm : ∑ i, (c i) ^ 2 = 3)
    (hzero : (c 0) ^ 2 = 1) (htop : (c 2) ^ 2 = 1) :
    ∀ i, c i = 1 ∨ c i = -1 := by
  have hs := hnorm
  simp [Fin.sum_univ_succ] at hs
  have hmiddle : (c 1) ^ 2 = 1 := by omega
  intro i
  fin_cases i
  · exact sq_eq_one_iff.mp hzero
  · exact sq_eq_one_iff.mp hmiddle
  · exact sq_eq_one_iff.mp htop

/-- Every ordered pair has coefficient plus or minus one. -/
theorem pair_coefficients_pm_one (c d : Fin 3 → ℤ)
    (hc : ∑ i, (c i) ^ 2 = 3) (hc0 : (c 0) ^ 2 = 1) (hc2 : (c 2) ^ 2 = 1)
    (hd : ∑ i, (d i) ^ 2 = 3) (hd0 : (d 0) ^ 2 = 1) (hd2 : (d 2) ^ 2 = 1)
    (i j : Fin 3) : c i * d j = 1 ∨ c i * d j = -1 := by
  rcases factor_coefficients_pm_one c hc hc0 hc2 i with hi | hi <;>
    rcases factor_coefficients_pm_one d hd hd0 hd2 j with hj | hj <;>
    simp [hi, hj]

private theorem diagonal_product_unique (d : Fin 3 → ℕ)
    (hzero : d 0 = 1) (hmid : 1 < d 1) (htop : d 1 < d 2)
    (hseparate : d 1 * d 1 ≠ d 2)
    (i j t : Fin 3) (h : d i * d j = d t * d t) : i = t ∧ j = t := by
  have hp : 0 < d 1 := by omega
  have hq : 0 < d 2 := by omega
  have hxx : d 1 < d 1 * d 1 := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hmid hp
  have hxy : d 1 * d 1 < d 1 * d 2 := Nat.mul_lt_mul_of_pos_left htop hp
  have hyx : d 2 < d 1 * d 2 := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hmid hq
  have hyy : d 1 * d 2 < d 2 * d 2 := Nat.mul_lt_mul_of_pos_right htop hq
  have hv (k : Fin 3) :
      d k = if k = 0 then 1 else if k = 1 then d 1 else d 2 := by
    fin_cases k <;> norm_num [hzero] <;> exact congrArg d (by decide)
  rw [hv i, hv j, hv t] at h
  fin_cases i <;> fin_cases j <;> fin_cases t <;>
    norm_num at h ⊢ <;> first | omega | nlinarith

/-- For split A2, each diagonal degree is unique among all nine products. -/
theorem split_diagonal_degree_unique (q : ℕ) (hq : 2 ≤ q)
    (i j t : Fin 3)
    (h : splitDegree q i * splitDegree q j = splitDegree q t * splitDegree q t) :
    i = t ∧ j = t := by
  refine diagonal_product_unique (splitDegree q) rfl ?_ ?_ ?_ i j t h
  · change 1 < q * (q + 1)
    have hm := Nat.mul_le_mul_left q (show 1 ≤ q + 1 by omega)
    simp only [mul_one] at hm
    omega
  · change q * (q + 1) < q ^ 3
    have hs : q + 1 < q * q := by
      have hm := Nat.mul_le_mul_left q hq
      omega
    have hm := Nat.mul_lt_mul_of_pos_left hs (show 0 < q by omega)
    simpa only [pow_succ, pow_two, pow_zero, one_mul, mul_assoc] using hm
  · change q * (q + 1) * (q * (q + 1)) ≠ q ^ 3
    have hs : q < (q + 1) * (q + 1) := by nlinarith
    have hp : 0 < q * q := by positivity
    have hm : q ^ 3 < q * (q + 1) * (q * (q + 1)) := by
      convert Nat.mul_lt_mul_of_pos_left hs hp using 1 <;> ring
    exact ne_of_gt hm

/-- The unitary assertion includes q=2, where the middle square is below q3. -/
theorem unitary_diagonal_degree_unique (q : ℕ) (hq : 2 ≤ q)
    (i j t : Fin 3)
    (h : unitaryDegree q i * unitaryDegree q j =
      unitaryDegree q t * unitaryDegree q t) : i = t ∧ j = t := by
  refine diagonal_product_unique (unitaryDegree q) rfl ?_ ?_ ?_ i j t h
  · change 1 < q * (q - 1)
    have hm := Nat.mul_le_mul hq (show 1 ≤ q - 1 by omega)
    omega
  · change q * (q - 1) < q ^ 3
    have hm : q * (q - 1) < q * q :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have ht : q * q ≤ q ^ 3 := by
      have hc := Nat.mul_le_mul_left (q * q) (show 1 ≤ q by omega)
      simpa only [mul_one, pow_succ, pow_two, pow_zero, one_mul] using hc
    exact lt_of_lt_of_le hm ht
  · change q * (q - 1) * (q * (q - 1)) ≠ q ^ 3
    by_cases htwo : q = 2
    · norm_num [htwo]
    · have hsub : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
      have htwo : 2 ≤ q - 1 := by omega
      have hs : q < (q - 1) * (q - 1) := by
        have hm := Nat.mul_le_mul_left (q - 1) htwo
        nlinarith
      have hp : 0 < q * q := by positivity
      have hm : q ^ 3 < q * (q - 1) * (q * (q - 1)) := by
        convert Nat.mul_lt_mul_of_pos_left hs hp using 1 <;> ring
      exact ne_of_gt hm

/-- A permissible split relabelling fixes each equal pair individually. -/
theorem split_relabelling_fixes_diagonal (q : ℕ) (hq : 2 ≤ q)
    (e : Equiv.Perm (Fin 3 × Fin 3))
    (he : ∀ p, splitDegree q (e p).1 * splitDegree q (e p).2 =
      splitDegree q p.1 * splitDegree q p.2) (i : Fin 3) : e (i, i) = (i, i) := by
  obtain ⟨hleft, hright⟩ := split_diagonal_degree_unique q hq
    (e (i, i)).1 (e (i, i)).2 i (he (i, i))
  exact Prod.ext hleft hright

/-- A permissible unitary relabelling fixes each equal pair individually. -/
theorem unitary_relabelling_fixes_diagonal (q : ℕ) (hq : 2 ≤ q)
    (e : Equiv.Perm (Fin 3 × Fin 3))
    (he : ∀ p, unitaryDegree q (e p).1 * unitaryDegree q (e p).2 =
      unitaryDegree q p.1 * unitaryDegree q p.2) (i : Fin 3) : e (i, i) = (i, i) := by
  obtain ⟨hleft, hright⟩ := unitary_diagonal_degree_unique q hq
    (e (i, i)).1 (e (i, i)).2 i (he (i, i))
  exact Prod.ext hleft hright

end Feit.F4EqualIsolatedArithmeticR34
