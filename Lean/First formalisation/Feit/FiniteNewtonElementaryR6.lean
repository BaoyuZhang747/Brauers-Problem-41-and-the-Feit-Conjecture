import Feit.FiniteNewtonDeterminantR3
import Feit.ImportedNewtonIdentitiesR6

/-! The signed power-sum substitution in the literal Newton recursion gives
the actual finite elementary symmetric polynomials.  The signed-index and
determinant consequences preserve all negative-index zero entries.  This
module does not identify the resulting determinant with the complete
Jacobi--Trudi determinant of the transposed diagram. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteNewtonElementaryR6
open FiniteNewtonDeterminantR3 MvPolynomial

variable (σ : Type*) [Fintype σ] (R : Type*) [CommRing R]

theorem esymm_newton_succ (n : ℕ) :
    (n + 1 : ℕ) * esymm σ R (n + 1) =
      ∑ i : Fin (n + 1),
        ((-1 : R) ^ i.val • psum σ R (i.val + 1)) * esymm σ R (n - i.val) := by
  classical
  rw [mul_esymm_eq_sum]
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun (i : Fin (n + 1)) _ => (n - i.val, i.val + 1))
    ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    constructor <;> omega
  · intro i _ j _ hij
    apply Fin.ext
    have := congrArg Prod.snd hij
    dsimp at this
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    refine ⟨⟨a.2 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · intro i _
    dsimp
    simp only [smul_eq_C_mul, map_pow, map_neg, map_one]
    have hsign : (-1 : MvPolynomial σ R) ^ (n + 1 + 1) * (-1) ^ (n - i.val) =
        (-1) ^ i.val := by
      rw [← pow_add, neg_one_pow_eq_pow_mod_two,
        neg_one_pow_eq_pow_mod_two i.val]
      congr 1
      omega
    calc
      (-1 : MvPolynomial σ R) ^ i.val * psum σ R (i.val + 1) *
          esymm σ R (n - i.val) =
        ((-1 : MvPolynomial σ R) ^ (n + 1 + 1) * (-1) ^ (n - i.val)) *
          psum σ R (i.val + 1) * esymm σ R (n - i.val) := by rw [hsign]
      _ = _ := by ring

variable [Algebra ℚ R]

theorem complete_signed_psum (n : ℕ) :
    complete (fun r => (-1 : R) ^ (r - 1) • psum σ R r) n = esymm σ R n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [complete_succ]
      have hs : (∑ i : Fin (n + 1),
          ((-1 : R) ^ (i.val + 1 - 1) • psum σ R (i.val + 1)) *
            complete (fun r => (-1 : R) ^ (r - 1) • psum σ R r) (n - i.val)) =
          ((n + 1 : ℕ) : ℚ) • esymm σ R (n + 1) := by
        calc
          _ = ∑ i : Fin (n + 1),
              ((-1 : R) ^ i.val • psum σ R (i.val + 1)) *
                esymm σ R (n - i.val) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [ih (n - i.val) (by omega), Nat.add_sub_cancel]
          _ = _ := by
            rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
            exact (esymm_newton_succ σ R n).symm
      rw [hs, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem signedComplete_signed_psum (d : ℤ) :
    signedComplete (fun r => (-1 : R) ^ (r - 1) • psum σ R r) d =
      if 0 ≤ d then esymm σ R d.toNat else 0 := by
  unfold signedComplete
  split_ifs <;> simp [complete_signed_psum]

theorem matrix_signed_psum {r : ℕ} (μ : Fin r → ℕ) :
    matrix (fun n => (-1 : R) ^ (n - 1) • psum σ R n) μ =
      fun i j => if 0 ≤ (μ i : ℤ) - i.val + j.val then
        esymm σ R ((μ i : ℤ) - i.val + j.val).toNat else 0 := by
  exact funext fun i => funext fun j => signedComplete_signed_psum σ R _

theorem determinant_signed_psum {r : ℕ} (μ : Fin r → ℕ) :
    determinant (fun n => (-1 : R) ^ (n - 1) • psum σ R n) μ =
      Matrix.det (fun i j => if 0 ≤ (μ i : ℤ) - i.val + j.val then
        esymm σ R ((μ i : ℤ) - i.val + j.val).toNat else 0) := by
  rw [determinant, matrix_signed_psum]

theorem diagramExpression_signed_psum (μ : YoungDiagram) :
    diagramExpression (fun n => (-1 : R) ^ (n - 1) • psum σ R n) μ =
      Matrix.det (fun i j : Fin (μ.colLen 0) =>
        if 0 ≤ (μ.rowLen i.val : ℤ) - i.val + j.val then
          esymm σ R ((μ.rowLen i.val : ℤ) - i.val + j.val).toNat else 0) :=
  determinant_signed_psum σ R _

end Feit.FiniteNewtonElementaryR6
