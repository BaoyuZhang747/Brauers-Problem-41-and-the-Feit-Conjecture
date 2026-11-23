import Feit.CarterProjectiveWordR24

/-! The literal raw gallery coefficient is determined by the weighted
decreasing steps. Its length defect and operator formula use no square root.
The original geometric caller must derive the paired length/raw-step laws. -/
noncomputable section
open scoped BigOperators
namespace Feit.CarterGalleryCoefficientR24
open CarterThetaWordInductionR14 CarterThetaCoefficientReturnR14
open RadicalAverageTranslationR14

def decreaseWeight (b ell : ℕ → ℕ) (j : ℕ) : ℕ :=
  if ell (j + 1) < ell j then b j else 0

def decreaseSum (b ell : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, decreaseWeight b ell j

theorem decreaseSum_succ (b ell : ℕ → ℕ) (k : ℕ) :
    decreaseSum b ell (k + 1) = decreaseSum b ell k + decreaseWeight b ell k := by
  exact Finset.sum_range_succ _ _

theorem length_defect (b ell : ℕ → ℕ) (k : ℕ)
    (hsteps : ∀ j < k,
      ell (j + 1) = b j + ell j ∨ ell j = b j + ell (j + 1)) :
    2 * decreaseSum b ell k + ell k = (∑ j ∈ Finset.range k, b j) + ell 0 := by
  revert hsteps
  induction k with
  | zero =>
    intro _
    simp [decreaseSum]
  | succ k ih =>
    intro hsteps
    have hi := ih (fun j hj => hsteps j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hs := hsteps k (Nat.lt_succ_self k)
    rw [decreaseSum_succ, Finset.sum_range_succ]
    unfold decreaseWeight
    split_ifs with hd
    · rcases hs with hs | hs <;> omega
    · rcases hs with hs | hs <;> omega

theorem coefficient_ne_zero (q : ℚ) (hq : q ≠ 0) (b ell : ℕ → ℕ) (k : ℕ) :
    (q ^ decreaseSum b ell k)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ hq)

variable {K G V U : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

theorem raw_word_value (H : ℕ → Subgroup G) (n : ℕ → G) (b ell : ℕ → ℕ)
    (F : ℕ → U → G → V) (q : ℚ) (k : ℕ)
    (hsteps : ∀ j < k,
      (ell (j + 1) = b j + ell j ∧ ∀ u,
        theta (K := K) (H j) (n j) (F j u) = F (j + 1) u) ∨
      (ell j = b j + ell (j + 1) ∧ ∀ u,
        theta (K := K) (H j) (n j) (F j u) =
          (((q ^ b j)⁻¹ : ℚ) : K) • F (j + 1) u)) :
    ∀ u, normalizedWord (K := K) H n b 1 k (F 0 u) =
      (((q ^ decreaseSum b ell k)⁻¹ : ℚ) : K) • F k u := by
  revert hsteps
  induction k with
  | zero =>
    intro _ u
    simp [normalizedWord, decreaseSum]
  | succ k ih =>
    intro hsteps u
    have hi := ih (fun j hj => hsteps j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hstep : theta (K := K) (H k) (n k) (F k u) =
        (((q ^ decreaseWeight b ell k)⁻¹ : ℚ) : K) • F (k + 1) u := by
      rcases hsteps k (Nat.lt_succ_self k) with ⟨hlen, hraw⟩ | ⟨hlen, hraw⟩
      · have hd : ¬ ell (k + 1) < ell k := by omega
        simpa only [decreaseWeight, if_neg hd, pow_zero, inv_one,
          Rat.cast_one, one_smul] using hraw u
      · by_cases hd : ell (k + 1) < ell k
        · simpa only [decreaseWeight, if_pos hd] using hraw u
        · have hb : b k = 0 := by omega
          simpa only [decreaseWeight, if_neg hd, hb, pow_zero, inv_one,
            Rat.cast_one, one_smul] using hraw u
    change rationalTheta (K := K) (H k) (n k) (1 ^ b k)
      (normalizedWord (K := K) H n b 1 k (F 0 u)) = _
    rw [hi u]
    change (((1 : ℚ) ^ b k : ℚ) : K) •
      theta (K := K) (H k) (n k)
        ((((q ^ decreaseSum b ell k)⁻¹ : ℚ) : K) • F k u) = _
    rw [one_pow, Rat.cast_one, one_smul, map_smul, hstep, smul_smul]
    have hc : (q ^ decreaseSum b ell k)⁻¹ * (q ^ decreaseWeight b ell k)⁻¹ =
        (q ^ decreaseSum b ell (k + 1))⁻¹ := by
      rw [decreaseSum_succ, pow_add, mul_inv_rev, mul_comm]
    rw [← Rat.cast_mul, hc]

end Feit.CarterGalleryCoefficientR24
