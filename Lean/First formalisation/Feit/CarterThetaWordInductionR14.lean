import Feit.CarterThetaNormalizationR14

/-! Finite value-level induction for the literal Carter averages.
Each step uses a raw additive formula or a raw inverse factorization and its
scalar reverse value. No inverse on the ambient function space is asserted.
Actual root geometry, moving landing and length signs must supply these local
hypotheses before this intermediate theorem is applied to a Carter gallery. -/
noncomputable section
namespace Feit.CarterThetaWordInductionR14
open RadicalAverageTranslationR14 CarterThetaCoefficientReturnR14
open CarterThetaNormalizationR14

variable {K G V : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

theorem increasing_value (H U W : Subgroup G) (n m : G)
    (s : ℚ) (b c : ℕ) (f : G → V)
    (hraw : theta (K := K) H n (theta (K := K) U m f) =
      theta (K := K) W (n * m) f) :
    rationalTheta (K := K) H n (s ^ b)
        (rationalTheta (K := K) U m (s ^ c) f) =
      rationalTheta (K := K) W (n * m) (s ^ (b + c)) f := by
  change ((s ^ b : ℚ) : K) • theta (K := K) H n
      (((s ^ c : ℚ) : K) • theta (K := K) U m f) =
    ((s ^ (b + c) : ℚ) : K) • theta (K := K) W (n * m) f
  rw [(theta (K := K) H n).map_smul, hraw, smul_smul, pow_add, Rat.cast_mul]

theorem decreasing_value (H D U W : Subgroup G) (n m : G)
    (s q : ℚ) (hs : s ≠ 0) (hq : q = s ^ 2) (b c : ℕ) (f : G → V)
    (hfactor : theta (K := K) U m f =
      theta (K := K) D n⁻¹ (theta (K := K) W (n * m) f))
    (hreverse : theta (K := K) H n
        (theta (K := K) D n⁻¹ (theta (K := K) W (n * m) f)) =
      ((q ^ b : ℚ) : K)⁻¹ • theta (K := K) W (n * m) f) :
    rationalTheta (K := K) H n (s ^ b)
        (rationalTheta (K := K) U m (s ^ (b + c)) f) =
      rationalTheta (K := K) W (n * m) (s ^ c) f := by
  change ((s ^ b : ℚ) : K) • theta (K := K) H n
      (((s ^ (b + c) : ℚ) : K) • theta (K := K) U m f) =
    ((s ^ c : ℚ) : K) • theta (K := K) W (n * m) f
  rw [(theta (K := K) H n).map_smul, hfactor, hreverse, smul_smul, smul_smul]
  apply congrArg (fun z : K => z • theta (K := K) W (n * m) f)
  subst q
  calc
    _ = (((s ^ b : ℚ) : K) * ((s ^ b : ℚ) : K) *
        (((s ^ 2) ^ b : ℚ) : K)⁻¹) * ((s ^ c : ℚ) : K) := by
      rw [pow_add, Rat.cast_mul]
      ac_rfl
    _ = ((s ^ c : ℚ) : K) := by rw [square_scalar_cancel s hs b, one_mul]

/-- Literal product of the first j representatives, in application order. -/
def representativeWord (n : ℕ → G) : ℕ → G
  | 0 => 1
  | j + 1 => n j * representativeWord n j

/-- The finite iterate of the existing rationalTheta maps. -/
def normalizedWord (H : ℕ → Subgroup G) (n : ℕ → G) (b : ℕ → ℕ) (s : ℚ) :
    ℕ → Module.End K (G → V)
  | 0 => LinearMap.id
  | j + 1 => (rationalTheta (K := K) (H j) (n j) (s ^ b j)).comp
      (normalizedWord H n b s j)

theorem normalizedWord_value (H D W : ℕ → Subgroup G) (n : ℕ → G)
    (b ell : ℕ → ℕ) (s q : ℚ) (hs : s ≠ 0) (hq : q = s ^ 2)
    (m : G) (f : G → V) (k : ℕ)
    (hsteps : ∀ j < k,
      (ell (j + 1) = b j + ell j ∧
        theta (K := K) (H j) (n j)
            (theta (K := K) (W j) (representativeWord n j * m) f) =
          theta (K := K) (W (j + 1)) (n j * (representativeWord n j * m)) f) ∨
      (ell j = b j + ell (j + 1) ∧
        theta (K := K) (W j) (representativeWord n j * m) f =
          theta (K := K) (D j) (n j)⁻¹
            (theta (K := K) (W (j + 1)) (n j * (representativeWord n j * m)) f) ∧
        theta (K := K) (H j) (n j)
            (theta (K := K) (D j) (n j)⁻¹
              (theta (K := K) (W (j + 1)) (n j * (representativeWord n j * m)) f)) =
          ((q ^ b j : ℚ) : K)⁻¹ •
            theta (K := K) (W (j + 1)) (n j * (representativeWord n j * m)) f)) :
    normalizedWord (K := K) H n b s k
        (rationalTheta (K := K) (W 0) m (s ^ ell 0) f) =
      rationalTheta (K := K) (W k) (representativeWord n k * m) (s ^ ell k) f := by
  revert hsteps
  induction k with
  | zero =>
    intro hsteps
    simp only [normalizedWord, LinearMap.id_apply, representativeWord, one_mul]
  | succ k ih =>
    intro hsteps
    change rationalTheta (K := K) (H k) (n k) (s ^ b k)
        (normalizedWord (K := K) H n b s k
          (rationalTheta (K := K) (W 0) m (s ^ ell 0) f)) =
      rationalTheta (K := K) (W (k + 1))
        ((n k * representativeWord n k) * m) (s ^ ell (k + 1)) f
    rw [ih (fun j hj => hsteps j (Nat.lt_trans hj (Nat.lt_succ_self k))), mul_assoc]
    rcases hsteps k (Nat.lt_succ_self k) with ⟨hlen, hraw⟩ | ⟨hlen, hfactor, hreverse⟩
    · rw [hlen]
      exact increasing_value (H k) (W k) (W (k + 1)) (n k)
        (representativeWord n k * m) s (b k) (ell k) f hraw
    · rw [hlen]
      exact decreasing_value (H k) (D k) (W k) (W (k + 1)) (n k)
        (representativeWord n k * m) s q hs hq (b k) (ell (k + 1)) f hfactor hreverse

end Feit.CarterThetaWordInductionR14
