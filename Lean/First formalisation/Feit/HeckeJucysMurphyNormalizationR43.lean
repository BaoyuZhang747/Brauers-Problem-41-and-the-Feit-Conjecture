import Feit.E6FullTwistNormalizationR43

/-! The elementary original normalization of additive Murphy elements.
From the Hecke quadratic relation and q*M_(k+1)=T_k*M_k*T_k+T_k,
derive Y_k=q^k*(1+(q-1)*M_k) for the recursive actual word family.
No scalar-square formula, eigenvalue or braid-product conclusion is assumed. -/
noncomputable section
namespace Feit.HeckeJucysMurphyNormalizationR43

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem normalized_step (q : K) (T M N : A)
    (hquad : T * T = (q - 1) • T + q • (1 : A))
    (hM : q • N = T * M * T + T) :
    T * (1 + (q - 1) • M) * T = q • (1 + (q - 1) • N) := by
  calc
    _ = T * T + (q - 1) • (T * M * T) := by
      simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc]
    _ = q • (1 : A) + (q - 1) • (T * M * T + T) := by
      rw [hquad, smul_add]
      abel
    _ = q • (1 + (q - 1) • N) := by
      rw [← hM]
      simp only [smul_add, smul_smul]
      rw [mul_comm (q - 1) q]

/-- Descending then ascending Murphy words, recursively on the original
generators. At k=0 this is the manuscript's Y_1=1. -/
def murphyWord (T : ℕ → A) : ℕ → A
  | 0 => 1
  | k + 1 => T k * murphyWord T k * T k

theorem murphyWord_normalized (q : K) (T M : ℕ → A)
    (hzero : M 0 = 0)
    (hquad : ∀ k, T k * T k = (q - 1) • T k + q • (1 : A))
    (hM : ∀ k, q • M (k + 1) = T k * M k * T k + T k) (k : ℕ) :
    murphyWord T k = q ^ k • (1 + (q - 1) • M k) := by
  induction k with
  | zero => simp [murphyWord, hzero]
  | succ k ih =>
    rw [murphyWord, ih, mul_smul_comm, smul_mul_assoc,
      normalized_step q (T k) (M k) (M (k + 1)) (hquad k) (hM k), smul_smul,
      ← pow_succ]

/-- The same deduction for a finite prefix: only the first n original
quadratic and Murphy recurrence equations are required. -/
theorem murphyWord_normalized_bounded (q : K) (T M : ℕ → A) (n : ℕ)
    (hzero : M 0 = 0)
    (hquad : ∀ k < n, T k * T k = (q - 1) • T k + q • (1 : A))
    (hM : ∀ k < n, q • M (k + 1) = T k * M k * T k + T k)
    (k : ℕ) (hk : k ≤ n) :
    murphyWord T k = q ^ k • (1 + (q - 1) • M k) := by
  induction k with
  | zero => simp [murphyWord, hzero]
  | succ k ih =>
    have hkn : k < n := by omega
    rw [murphyWord, ih (by omega), mul_smul_comm, smul_mul_assoc,
      normalized_step q (T k) (M k) (M (k + 1)) (hquad k hkn) (hM k hkn), smul_smul,
      ← pow_succ]

/-- The level-one, charge-zero additive Murphy elements, with M_1=0. -/
def additiveMurphy (q : K) (T : ℕ → A) : ℕ → A
  | 0 => 0
  | k + 1 => q⁻¹ • (T k * additiveMurphy q T k * T k + T k)

theorem additiveMurphy_recurrence (q : K) (hq : q ≠ 0) (T : ℕ → A) (k : ℕ) :
    q • additiveMurphy q T (k + 1) = T k * additiveMurphy q T k * T k + T k := by
  rw [additiveMurphy, smul_smul, mul_inv_cancel₀ hq, one_smul]

theorem recursive_normalized_bounded (q : K) (hq : q ≠ 0) (T : ℕ → A) (n : ℕ)
    (hquad : ∀ k < n, T k * T k = (q - 1) • T k + q • (1 : A))
    (k : ℕ) (hk : k ≤ n) :
    murphyWord T k = q ^ k • (1 + (q - 1) • additiveMurphy q T k) :=
  murphyWord_normalized_bounded q T (additiveMurphy q T) n rfl hquad
    (fun i _ => additiveMurphy_recurrence q hq T i) k hk

end Feit.HeckeJucysMurphyNormalizationR43
