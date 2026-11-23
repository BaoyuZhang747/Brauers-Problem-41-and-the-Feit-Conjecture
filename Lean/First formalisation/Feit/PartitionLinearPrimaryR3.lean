import Feit.UnipotentPrimaryPartitionR3
import Feit.MatrixEigenKernelExtensionR3
import Feit.PartitionJordanKernelR3
import Feit.WeightedMatrixFiltrationR2

/-! Literal linear unipotent representatives `1 + D` for every partition.
The matrices are units by actual nilpotence. Their primary labels are the
given partition at one and empty elsewhere, also after field embedding. -/

noncomputable section
universe u t
namespace Feit.PartitionLinearPrimaryR3
open PartitionJordanStringsR3 PartitionJordanKernelR3 CenteredJordanSumR2
open MatrixPrimaryPartitionR3 MatrixEigenKernelCoefficientsR3 MatrixEigenKernelExtensionR3
open UnipotentPrimaryPartitionR3 NilpotentJordanBasisInputR3
open scoped BigOperators

variable (K : Type t) [Field K] (n : ℕ) (π : PartitionOf n)

theorem operator_nilpotent : IsNilpotent (operator K n π) := by
  have h : IsNilpotent (shiftOperator (lengths π.val) K) := by
    apply WeightedMatrixFiltrationR2.isNilpotent_of_positive_filtration
      (fun i => -weights (lengths π.val) i) 2 (by decide)
    intro i j hij
    change -weights (lengths π.val) i - -weights (lengths π.val) j < 2 at hij
    exact shiftOperator_mem_grade (lengths π.val) K i j (by omega)
  exact h.map (Matrix.reindexRingEquiv K
    (StandardLinearInductionR3.indexEquiv (lengths π.val) n
      (sum_lengths_of_card π.val π.property))).toRingHom

def linearElement : (Matrix (Fin n) (Fin n) K)ˣ :=
  (operator_nilpotent K n π).isUnit_one_add.unit

@[simp] theorem linearElement_val :
    (linearElement K n π).val = 1 + operator K n π := IsUnit.unit_spec _

theorem element_nilpotent : IsNilpotent ((linearElement K n π).val - 1) := by
  rw [linearElement_val, add_sub_cancel_left]
  exact operator_nilpotent K n π

variable (L : Type u) [Field L] (e : K →+* L)

theorem embedded_nilpotent : IsNilpotent ((linearElement K n π).val.map e - 1) := by
  have h := (element_nilpotent K n π).map e.mapMatrix
  rw [map_sub, map_one] at h
  exact h

theorem embedded_profile_one (k : ℕ) :
    profile ((linearElement K n π).val.map e) 1 k =
      Module.finrank K (LinearMap.ker (operator K n π ^ k).mulVecLin) := by
  have h := profile_embedding e (linearElement K n π).val 1 k
  rw [map_one] at h
  apply h.trans
  change Module.finrank K (LinearMap.ker
    (((linearElement K n π).val - (1 : K) • 1) ^ k).mulVecLin) = _
  rw [one_smul, linearElement_val, add_sub_cancel_left]

variable (hJordan : NilpotentJordanBasisInput.{u, u})

theorem primary_one :
    primaryPartition hJordan ((linearElement K n π).val.map e) 1 = π.val := by
  have hc (k : ℕ) :
      (primaryPartition hJordan ((linearElement K n π).val.map e) 1).colLen k =
        π.val.colLen k := by
    rw [primaryPartition_colLen, embedded_profile_one, embedded_profile_one,
      power_kernel_increment, Nat.add_sub_cancel_left]
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, hc j]

theorem primary_ne_one (a : L) (ha : a ≠ 1) :
    primaryPartition hJordan ((linearElement K n π).val.map e) a = ⊥ :=
  primaryPartition_ne_one hJordan _ (embedded_nilpotent K n π L e) a ha

end Feit.PartitionLinearPrimaryR3
