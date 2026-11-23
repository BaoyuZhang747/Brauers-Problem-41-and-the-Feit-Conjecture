import Feit.MatrixUnitPrimarySupportR3
import Mathlib.RingTheory.Nilpotent.Basic

/-! Actual primary data of a unipotent matrix. Nilpotence of A-1 makes every
other shifted matrix invertible, so its primary partition is empty. At one,
the canonical primary partition is the canonical partition of A-1 itself. -/

noncomputable section
universe u v
namespace Feit.UnipotentPrimaryPartitionR3
open MatrixPrimaryPartitionR3 MatrixPrimarySupportR3 MatrixGeneralizedEigenNilpotentR3
open MatrixEigenKernelCoefficientsR3 NilpotentJordanBasisInputR3

variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]

theorem shifted_isUnit (A : Matrix I I K) (hA : IsNilpotent (A - 1))
    (a : K) (ha : a ≠ 1) : IsUnit (A - a • 1) := by
  have hu : IsUnit ((1 - a) • (1 : Matrix I I K)) := by
    rw [Algebra.smul_def, mul_one]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha.symm)).map
      (algebraMap K (Matrix I I K))
  have hc : Commute (A - 1) ((1 - a) • (1 : Matrix I I K)) := by
    show (A - 1) * ((1 - a) • 1) = ((1 - a) • 1) * (A - 1)
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have he : (A - 1) + (1 - a) • (1 : Matrix I I K) = A - a • 1 := by
    rw [sub_smul, one_smul]
    abel
  rw [← he]
  exact hA.isUnit_add_right_of_commute hu hc

theorem eigenKernel_eq_bot (A : Matrix I I K) (hA : IsNilpotent (A - 1))
    (a : K) (ha : a ≠ 1) (k : ℕ) : eigenKernel A a k = ⊥ := by
  obtain ⟨w, hw⟩ := (shifted_isUnit A hA a ha).pow k
  unfold eigenKernel
  rw [← hw]
  exact LinearMap.ker_eq_bot.mpr (MatrixSimilarityKernelsR3.unitLinearEquiv w).injective

theorem nilpotent_mulVecLin (A : Matrix I I K) (hA : IsNilpotent A) : IsNilpotent A.mulVecLin := by
  obtain ⟨n, hn⟩ := hA
  refine ⟨n, ?_⟩
  rw [← ActualJordanModelUniquenessR3.mulVecLin_pow, hn, Matrix.mulVecLin_zero]

variable (hJordan : NilpotentJordanBasisInput.{u, max u v})

theorem primaryPartition_ne_one (A : Matrix I I K) (hA : IsNilpotent (A - 1))
    (a : K) (ha : a ≠ 1) : primaryPartition hJordan A a = ⊥ := by
  apply (diagram_card_eq_zero _).mp
  rw [primaryPartition_card]
  unfold profile
  rw [eigenKernel_eq_bot A hA a ha]
  exact finrank_bot K (I → K)

theorem primaryPartition_one (A : Matrix I I K) (hA : IsNilpotent (A - 1)) :
    primaryPartition hJordan A 1 = NilpotentPartitionR3.partition hJordan K (A - 1).mulVecLin
      (nilpotent_mulVecLin (A - 1) hA) := by
  apply NilpotentPartitionR3.partition_eq_of_kernel_dimensions hJordan K
  intro k
  rw [restriction_power_kernel_profile]
  unfold profile eigenKernel
  rw [one_smul, ActualJordanModelUniquenessR3.mulVecLin_pow]

end Feit.UnipotentPrimaryPartitionR3
