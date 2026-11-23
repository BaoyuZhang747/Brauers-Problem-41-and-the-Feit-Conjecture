import Feit.GeneralizedEigenNilpotentR3
import Feit.MatrixEigenKernelCoefficientsR3
import Feit.ActualJordanModelUniquenessR3

/-! Matrix specialization of the actual primary nilpotent restriction.
Its space is exactly ker((A-aI)^n), where n is the matrix size, and its
entire power-kernel profile is the literal matrix profile already used
for Frobenius-orbit invariance. No Jordan existence input is used. -/

noncomputable section
namespace Feit.MatrixGeneralizedEigenNilpotentR3
open MatrixEigenKernelCoefficientsR3

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

abbrev space (A : Matrix I I K) (a : K) : Submodule K (I → K) :=
  GeneralizedEigenNilpotentR3.space A.mulVecLin a

def restriction (A : Matrix I I K) (a : K) : Module.End K (space A a) :=
  GeneralizedEigenNilpotentR3.restriction A.mulVecLin a

theorem shifted_mulVecLin (A : Matrix I I K) (a : K) :
    (A - a • 1).mulVecLin = A.mulVecLin - a • 1 := by
  ext v i
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec]

theorem shifted_power_mulVecLin (A : Matrix I I K) (a : K) (k : ℕ) :
    ((A - a • 1) ^ k).mulVecLin = (A.mulVecLin - a • 1) ^ k := by
  rw [ActualJordanModelUniquenessR3.mulVecLin_pow, shifted_mulVecLin]

theorem space_eq_eigenKernel (A : Matrix I I K) (a : K) :
    space A a = eigenKernel A a (Fintype.card I) := by
  rw [space, GeneralizedEigenNilpotentR3.space_eq_stabilized_kernel]
  have hd : Module.finrank K (I → K) = Fintype.card I := by simp
  rw [hd]
  unfold eigenKernel
  rw [shifted_power_mulVecLin]

theorem restriction_pow_card (A : Matrix I I K) (a : K) :
    (restriction A a) ^ Fintype.card I = 0 := by
  have hd : Module.finrank K (I → K) = Fintype.card I := by simp
  simpa only [restriction, hd] using
    GeneralizedEigenNilpotentR3.restriction_pow_finrank A.mulVecLin a

theorem restriction_isNilpotent (A : Matrix I I K) (a : K) :
    IsNilpotent (restriction A a) := ⟨Fintype.card I, restriction_pow_card A a⟩

theorem restriction_power_kernel_profile (A : Matrix I I K) (a : K) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((restriction A a) ^ k)) = profile A a k := by
  rw [restriction, GeneralizedEigenNilpotentR3.finrank_power_kernel]
  unfold profile eigenKernel
  rw [shifted_power_mulVecLin]

theorem finrank_space_profile (A : Matrix I I K) (a : K) :
    Module.finrank K (space A a) = profile A a (Fintype.card I) := by
  rw [space_eq_eigenKernel]
  rfl

theorem eigenKernel_stabilizes (A : Matrix I I K) (a : K) (k : ℕ)
    (hk : Fintype.card I ≤ k) : eigenKernel A a k = space A a := by
  rw [space_eq_eigenKernel]
  unfold eigenKernel
  rw [shifted_power_mulVecLin, shifted_power_mulVecLin]
  simpa using (Module.End.ker_pow_eq_ker_pow_finrank_of_le
    (f := A.mulVecLin - a • 1) (show Module.finrank K (I → K) ≤ k by simpa using hk))

end Feit.MatrixGeneralizedEigenNilpotentR3
