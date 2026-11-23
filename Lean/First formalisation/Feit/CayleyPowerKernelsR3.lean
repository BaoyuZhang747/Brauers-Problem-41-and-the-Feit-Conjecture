import Feit.MatrixCommutingUnitKernelsR3
import Feit.CenteredUnitaryFilteredCayleyR2

/-! The actual inverse Cayley map preserves every nilpotent power kernel.
The proof constructs the commuting invertible denominator, then applies the
same-vector-space kernel equality. The source specialization is the actual
unit in the signed-unitary positive filtration, in every characteristic. -/

noncomputable section
namespace Feit.CayleyPowerKernelsR3
open AllCharacteristicCayleyR2 MatrixCommutingUnitKernelsR3

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem uncayley_sub_one (δ ε : K) (hsum : δ + ε = 1)
    (x : Matrix I I K) (hx : IsNilpotent x) :
    uncayley δ ε x - 1 = x * Ring.inverse (1 - δ • x) := by
  rw [uncayley_eq_one_add_fraction δ ε hsum x hx, add_sub_cancel_left]
  simp only [fraction, neg_smul, ← sub_eq_add_neg]

theorem commute_inverse_denominator (δ : K) (x : Matrix I I K) (hx : IsNilpotent x) :
    Commute x (Ring.inverse (1 - δ • x)) := by
  apply commute_inverse _ (uncayley_denominator_isUnit δ x hx)
  apply (Commute.one_right x).sub_right
  show x * (δ • x) = (δ • x) * x
  rw [mul_smul_comm, smul_mul_assoc]

theorem inverse_denominator_isUnit (δ : K) (x : Matrix I I K) (hx : IsNilpotent x) :
    IsUnit (Ring.inverse (1 - δ • x)) := by
  obtain ⟨u, hu⟩ := uncayley_denominator_isUnit δ x hx
  rw [← hu, Ring.inverse_unit]
  exact (u⁻¹).isUnit

/-- Equality of the actual subspaces, not just of their dimensions. -/
theorem uncayley_power_ker_eq (δ ε : K) (hsum : δ + ε = 1)
    (x : Matrix I I K) (hx : IsNilpotent x) (k : ℕ) :
    LinearMap.ker ((uncayley δ ε x - 1) ^ k).mulVecLin =
      LinearMap.ker (x ^ k).mulVecLin := by
  rw [uncayley_sub_one δ ε hsum x hx]
  exact ker_mul_pow_eq x _ (commute_inverse_denominator δ x hx)
    (inverse_denominator_isUnit δ x hx) k

theorem uncayley_power_ker_finrank (δ ε : K) (hsum : δ + ε = 1)
    (x : Matrix I I K) (hx : IsNilpotent x) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((uncayley δ ε x - 1) ^ k).mulVecLin) =
      Module.finrank K (LinearMap.ker (x ^ k).mulVecLin) := by
  rw [uncayley_power_ker_eq δ ε hsum x hx k]

/-- The genuine inverse Cayley matrix unit has the same power kernels. -/
theorem uncayleyUnit_power_ker_eq (δ ε : K) (hsum : δ + ε = 1)
    (x : Matrix I I K) (hx : IsNilpotent x) (k : ℕ) :
    LinearMap.ker (((uncayleyUnit δ ε x hx).val - 1) ^ k).mulVecLin =
      LinearMap.ker (x ^ k).mulVecLin := by
  rw [uncayleyUnit_val]
  exact uncayley_power_ker_eq δ ε hsum x hx k

theorem cayley_power_ker_eq (δ ε : K) (hsum : δ + ε = 1)
    (u : Matrix I I K) (hu : IsNilpotent (u - 1)) (k : ℕ) :
    LinearMap.ker (cayley δ ε u ^ k).mulVecLin =
      LinearMap.ker ((u - 1) ^ k).mulVecLin := by
  have h := uncayley_power_ker_eq δ ε hsum _ (cayley_nilpotent δ ε hsum u hu) k
  rw [uncayley_cayley δ ε hsum u hu] at h
  exact h.symm

section Source
open CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open QuadraticFiniteFieldTraceOneR2 WeightedMatrixFiltrationR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem sourceUncayley_power_ker_eq (x : SourceMatrix K lengths)
    (hx : IsNilpotent x) (k : ℕ) :
    LinearMap.ker ((sourceUncayley F K hquad lengths x - 1) ^ k).mulVecLin =
      LinearMap.ker (x ^ k).mulVecLin :=
  uncayley_power_ker_eq _ _ (delta_add_sigma F K hquad) x hx k

/-- The concrete filtered unitary inverse image retains all power kernels;
nilpotence is derived from actual positive support. -/
theorem filtered_power_ker_eq (a : ℤ) (ha : 0 < a) (x : SourceMatrix K lengths)
    (hx : x ∈ filtration K (CenteredJordanSumR2.weights lengths) a)
    (hskew : IsHSkew F K hquad lengths x) (k : ℕ) :
    LinearMap.ker (((uncayleyUnitInFiltration F K hquad lengths a ha x hx hskew).val.val - 1) ^ k).mulVecLin =
      LinearMap.ker (x ^ k).mulVecLin := by
  rw [uncayleyUnitInFiltration_val]
  exact sourceUncayley_power_ker_eq F K hquad lengths x
    (isNilpotent_of_positive_filtration _ a ha x hx) k

theorem filtered_power_ker_finrank (a : ℤ) (ha : 0 < a) (x : SourceMatrix K lengths)
    (hx : x ∈ filtration K (CenteredJordanSumR2.weights lengths) a)
    (hskew : IsHSkew F K hquad lengths x) (k : ℕ) :
    Module.finrank K (LinearMap.ker
      (((uncayleyUnitInFiltration F K hquad lengths a ha x hx hskew).val.val - 1) ^ k).mulVecLin) =
      Module.finrank K (LinearMap.ker (x ^ k).mulVecLin) := by
  rw [filtered_power_ker_eq F K hquad lengths a ha x hx hskew k]

end Source
end Feit.CayleyPowerKernelsR3
