import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Multiplication by an actual commuting matrix unit preserves the kernels
of all powers. The equality is on the same vector space, not merely an equality
of dimensions. This also covers exponent zero and empty matrix indices. -/

noncomputable section
namespace Feit.MatrixCommutingUnitKernelsR3

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem ker_mul_pow_eq (A B : Matrix I I K) (hc : Commute A B)
    (hB : IsUnit B) (k : ℕ) :
    LinearMap.ker (Matrix.mulVecLin ((A * B) ^ k)) =
      LinearMap.ker (Matrix.mulVecLin (A ^ k)) := by
  have hinj : Function.Injective (Matrix.mulVec (B ^ k)) :=
    Matrix.mulVec_injective_iff_isUnit.mpr (hB.pow k)
  ext v
  change ((A * B) ^ k).mulVec v = 0 ↔ (A ^ k).mulVec v = 0
  rw [hc.mul_pow k, (hc.pow_pow k k).eq, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    apply hinj
    simpa only [Matrix.mulVec_zero] using h
  · intro h
    rw [h, Matrix.mulVec_zero]

theorem ker_unit_mul_pow_eq (B A : Matrix I I K) (hc : Commute B A)
    (hB : IsUnit B) (k : ℕ) :
    LinearMap.ker (Matrix.mulVecLin ((B * A) ^ k)) =
      LinearMap.ker (Matrix.mulVecLin (A ^ k)) := by
  rw [hc.eq]
  exact ker_mul_pow_eq A B hc.symm hB k

theorem finrank_ker_mul_pow (A B : Matrix I I K) (hc : Commute A B)
    (hB : IsUnit B) (k : ℕ) :
    Module.finrank K (LinearMap.ker (Matrix.mulVecLin ((A * B) ^ k))) =
      Module.finrank K (LinearMap.ker (Matrix.mulVecLin (A ^ k))) := by
  rw [ker_mul_pow_eq A B hc hB k]

end Feit.MatrixCommutingUnitKernelsR3
