import Feit.CarterThetaWordInductionR14

/-! Unnormalized words retain one nonzero rational projective coefficient
before all input vectors. The original geometric caller supplies each raw
step; no square root or normalized composition is needed. -/
noncomputable section
namespace Feit.CarterProjectiveWordR24
open CarterThetaWordInductionR14 CarterThetaCoefficientReturnR14
open RadicalAverageTranslationR14

variable {K G V U : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

theorem exists_scalar (H : ℕ → Subgroup G) (n : ℕ → G) (b : ℕ → ℕ)
    (F : ℕ → U → G → V) (k : ℕ)
    (hsteps : ∀ j < k, ∃ c : ℚ, c ≠ 0 ∧ ∀ u,
      theta (K := K) (H j) (n j) (F j u) = (c : K) • F (j + 1) u) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ u,
      normalizedWord (K := K) H n b 1 k (F 0 u) = (c : K) • F k u := by
  revert hsteps
  induction k with
  | zero =>
    intro hsteps
    refine ⟨1, one_ne_zero, ?_⟩
    intro u
    simp only [normalizedWord, LinearMap.id_apply, Rat.cast_one, one_smul]
  | succ k ih =>
    intro hsteps
    obtain ⟨r, hr, hword⟩ := ih (fun j hj =>
      hsteps j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    obtain ⟨c, hc, hstep⟩ := hsteps k (Nat.lt_succ_self k)
    refine ⟨r * c, mul_ne_zero hr hc, ?_⟩
    intro u
    change rationalTheta (K := K) (H k) (n k) (1 ^ b k)
      (normalizedWord (K := K) H n b 1 k (F 0 u)) = _
    rw [hword u]
    change (((1 : ℚ) ^ b k : ℚ) : K) •
      theta (K := K) (H k) (n k) ((r : K) • F k u) = _
    rw [one_pow, Rat.cast_one, one_smul, map_smul, hstep u, smul_smul,
      Rat.cast_mul]

end Feit.CarterProjectiveWordR24
