import Feit.JordanStringPowerKernelR3
import Feit.CenteredJordanSumR2

/-! The actual power-kernel dimensions of the block-diagonal centered nilpotent.
This supplies concrete Jordan-type invariants without any classification input. -/

noncomputable section
namespace Feit.CenteredJordanPowerKernelR3
open JordanStringMatricesR2 JordanStringPowerKernelR3 CenteredJordanSumR2
open scoped Matrix BigOperators

variable (K : Type*) [Field K]
variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem shiftOperator_pow (k : ℕ) :
    shiftOperator lengths K ^ k = Matrix.blockDiagonal' (fun s => shift K (lengths s) ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    ext ⟨s, i⟩ ⟨t, j⟩
    by_cases h : s = t
    · subst t
      simp [Matrix.blockDiagonal'_apply, Matrix.one_apply]
    · simp [Matrix.blockDiagonal'_apply, Matrix.one_apply, h]
  | succ k ih =>
    rw [pow_succ, ih, shiftOperator, ← Matrix.blockDiagonal'_mul]
    congr 1

theorem power_mulVec (k : ℕ) (v : Index lengths → K) (s : S) (i : Fin (lengths s)) :
    ((shiftOperator lengths K ^ k) *ᵥ v) ⟨s, i⟩ =
      ((shift K (lengths s) ^ k) *ᵥ (fun j => v ⟨s, j⟩)) i := by
  rw [shiftOperator_pow]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]

theorem mem_power_ker_iff (k : ℕ) (v : Index lengths → K) :
    v ∈ LinearMap.ker (shiftOperator lengths K ^ k).mulVecLin ↔
      ∀ s, (fun i => v ⟨s, i⟩) ∈ LinearMap.ker (shift K (lengths s) ^ k).mulVecLin := by
  change ((shiftOperator lengths K ^ k) *ᵥ v = 0) ↔ _
  constructor
  · intro hv s
    change (shift K (lengths s) ^ k) *ᵥ (fun i => v ⟨s, i⟩) = 0
    funext i
    rw [← power_mulVec K lengths k v s i]
    exact congrFun hv ⟨s, i⟩
  · intro hv
    funext ⟨s, i⟩
    rw [power_mulVec]
    exact congrFun (hv s) i

def powerKernelEquiv (k : ℕ) :
    LinearMap.ker (shiftOperator lengths K ^ k).mulVecLin ≃ₗ[K]
      (∀ s, LinearMap.ker (shift K (lengths s) ^ k).mulVecLin) where
  toFun v s := ⟨fun i => v.val ⟨s, i⟩,
    (mem_power_ker_iff K lengths k v.val).mp v.property s⟩
  invFun f := ⟨fun i => (f i.1).val i.2, by
    apply (mem_power_ker_iff K lengths k _).mpr
    intro s
    exact (f s).property⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    rfl
  right_inv f := by
    funext s
    apply Subtype.ext
    rfl
  map_add' v w := rfl
  map_smul' a v := rfl

theorem finrank_power_ker (k : ℕ) :
    Module.finrank K (LinearMap.ker (shiftOperator lengths K ^ k).mulVecLin) =
      ∑ s, min (lengths s) k := by
  rw [(powerKernelEquiv K lengths k).finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro s _
  exact JordanStringPowerKernelR3.finrank_power_ker K (lengths s) k

theorem power_kernel_increment (k : ℕ) :
    Module.finrank K (LinearMap.ker (shiftOperator lengths K ^ (k + 1)).mulVecLin) =
      Module.finrank K (LinearMap.ker (shiftOperator lengths K ^ k).mulVecLin) +
        (Finset.univ.filter (fun s => k < lengths s)).card := by
  rw [finrank_power_ker, finrank_power_ker]
  have h (s : S) : min (lengths s) (k + 1) = min (lengths s) k +
      (if k < lengths s then 1 else 0) := by split_ifs <;> omega
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  congr 1
  simp

end Feit.CenteredJordanPowerKernelR3
