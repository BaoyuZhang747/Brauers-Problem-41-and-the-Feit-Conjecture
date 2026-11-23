import Feit.PartitionJordanStringsR3
import Feit.StandardLinearInductionR3
import Feit.PowerKernelSimilarityR3

/-! The partition label is detected by the actual power kernels of its
constructed Jordan operator, in the same standard coordinates used by the
induced family. This does not assume or prove a general Jordan classification. -/

noncomputable section
namespace Feit.PartitionJordanKernelR3
open PartitionJordanStringsR3 CenteredJordanSumR2
open scoped BigOperators Matrix

variable (μ : YoungDiagram) (k : ℕ)

def columnRowsEquiv :
    ↥(Finset.univ.filter (fun i : Row μ => k < lengths μ i)) ≃ Fin (μ.colLen k) where
  toFun i := ⟨i.val.val, YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp i.property).2)⟩
  invFun j := ⟨⟨j.val, j.isLt.trans_le (μ.colLen_anti 0 k (Nat.zero_le _))⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr j.isLt)⟩⟩
  left_inv i := by cases i; rfl
  right_inv j := by cases j; rfl

theorem column_count :
    (Finset.univ.filter (fun i : Row μ => k < lengths μ i)).card = μ.colLen k := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr (columnRowsEquiv μ k)

variable (K : Type*) [Field K] (n : ℕ) (π : PartitionOf n)

/-- The actual row-block nilpotent in the same standard Fin(n) coordinates. -/
def operator : Matrix (Fin n) (Fin n) K :=
  Matrix.reindexRingEquiv K
    (StandardLinearInductionR3.indexEquiv (lengths π.val) n (sum_lengths_of_card π.val π.property))
    (shiftOperator (lengths π.val) K)

theorem finrank_power_ker (k : ℕ) :
    Module.finrank K (LinearMap.ker (operator K n π ^ k).mulVecLin) =
      ∑ i, min (lengths π.val i) k := by
  let e := StandardLinearInductionR3.indexEquiv (lengths π.val) n
    (sum_lengths_of_card π.val π.property)
  let E := LinearEquiv.funCongrLeft K K e.symm
  have hpow : operator K n π ^ k =
      Matrix.reindexRingEquiv K e (shiftOperator (lengths π.val) K ^ k) :=
    (map_pow (Matrix.reindexRingEquiv K e) _ k).symm
  have h (v : Index (lengths π.val) → K) :
      E ((shiftOperator (lengths π.val) K ^ k).mulVecLin v) =
        (operator K n π ^ k).mulVecLin (E v) := by
    rw [hpow]
    change E ((shiftOperator (lengths π.val) K ^ k).mulVecLin v) =
      (Matrix.reindex e e (shiftOperator (lengths π.val) K ^ k)).mulVecLin (E v)
    rw [Matrix.mulVecLin_reindex]
    change E ((shiftOperator (lengths π.val) K ^ k).mulVecLin v) =
      E ((shiftOperator (lengths π.val) K ^ k).mulVecLin
        ((LinearEquiv.funCongrLeft K K e) (E v)))
    have hv : (LinearEquiv.funCongrLeft K K e) (E v) = v := by
      funext i
      change v (e.symm (e i)) = v i
      rw [e.symm_apply_apply]
    rw [hv]
  rw [← (PowerKernelSimilarityR3.kernelEquiv E _ _ h).finrank_eq]
  exact CenteredJordanPowerKernelR3.finrank_power_ker K (lengths π.val) k

theorem power_kernel_increment (k : ℕ) :
    Module.finrank K (LinearMap.ker (operator K n π ^ (k + 1)).mulVecLin) =
      Module.finrank K (LinearMap.ker (operator K n π ^ k).mulVecLin) + π.val.colLen k := by
  rw [finrank_power_ker, finrank_power_ker]
  have h := CenteredJordanPowerKernelR3.power_kernel_increment K (lengths π.val) k
  simpa only [CenteredJordanPowerKernelR3.finrank_power_ker, column_count] using h

end Feit.PartitionJordanKernelR3
