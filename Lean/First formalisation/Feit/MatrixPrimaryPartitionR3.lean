import Feit.MatrixGeneralizedEigenNilpotentR3
import Feit.NilpotentPartitionR3
import Feit.MatrixSimilarityKernelsR3

/-! Canonical primary partitions of actual matrices. The only published
input is the transparent universal existence of a nilpotent Jordan basis.
The primary space, restriction nilpotence, partition, size, kernel profile
and invariance are all derived. No free class-label map is an input. -/

noncomputable section
universe u v
namespace Feit.MatrixPrimaryPartitionR3
open MatrixGeneralizedEigenNilpotentR3 MatrixEigenKernelCoefficientsR3
open NilpotentJordanBasisInputR3

variable (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]

def primaryPartition (A : Matrix I I K) (a : K) : YoungDiagram :=
  NilpotentPartitionR3.partition hJordan K (restriction A a) (restriction_isNilpotent A a)

theorem primaryPartition_model (A : Matrix I I K) (a : K) :
    ActualPartitionModelR3.HasPartitionModel K (restriction A a) (primaryPartition hJordan A a) :=
  NilpotentPartitionR3.partition_spec hJordan K (restriction A a) (restriction_isNilpotent A a)

theorem primaryPartition_card (A : Matrix I I K) (a : K) :
    (primaryPartition hJordan A a).card = profile A a (Fintype.card I) := by
  rw [primaryPartition, NilpotentPartitionR3.partition_card, finrank_space_profile]

theorem primaryPartition_kernel_increment (A : Matrix I I K) (a : K) (k : ℕ) :
    profile A a (k + 1) = profile A a k + (primaryPartition hJordan A a).colLen k := by
  have h := NilpotentPartitionR3.partition_kernel_increment hJordan K (restriction A a)
    (restriction_isNilpotent A a) k
  simpa only [primaryPartition, restriction_power_kernel_profile] using h

theorem primaryPartition_colLen (A : Matrix I I K) (a : K) (k : ℕ) :
    (primaryPartition hJordan A a).colLen k = profile A a (k + 1) - profile A a k := by
  rw [primaryPartition_kernel_increment hJordan A a k, Nat.add_sub_cancel_left]

theorem primaryPartition_independent (hJordan' : NilpotentJordanBasisInput.{u, max u v})
    (A : Matrix I I K) (a : K) :
    primaryPartition hJordan A a = primaryPartition hJordan' A a :=
  NilpotentPartitionR3.partition_independent hJordan K hJordan' (restriction A a)
    (restriction_isNilpotent A a) (restriction_isNilpotent A a)

variable {J : Type v} [Fintype J] [DecidableEq J]

theorem primaryPartition_eq_of_profiles (A : Matrix I I K) (B : Matrix J J K)
    (a b : K) (h : ∀ k, profile A a k = profile B b k) :
    primaryPartition hJordan A a = primaryPartition hJordan B b := by
  apply NilpotentPartitionR3.partition_eq_of_kernel_dimensions hJordan K
  intro k
  simpa only [primaryPartition, restriction_power_kernel_profile] using h k

theorem primaryPartition_coefficients (σ : K ≃+* K) (A : Matrix I I K) (a : K) :
    primaryPartition hJordan (A.map σ) (σ a) = primaryPartition hJordan A a := by
  apply primaryPartition_eq_of_profiles
  exact profile_map σ A a

theorem primaryPartition_conjugate (g : (Matrix I I K)ˣ) (A : Matrix I I K) (a : K) :
    primaryPartition hJordan (g.val * A * g.inv) a = primaryPartition hJordan A a := by
  apply primaryPartition_eq_of_profiles
  intro k
  exact (MatrixSimilarityKernelsR3.generalized_kernel_finrank_conjugate g A a k).symm

end Feit.MatrixPrimaryPartitionR3

