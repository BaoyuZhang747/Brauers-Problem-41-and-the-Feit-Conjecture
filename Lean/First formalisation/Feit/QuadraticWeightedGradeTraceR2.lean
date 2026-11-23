import Feit.QuadraticSkewPairingDescentR2
import Feit.WeightedHermitianGradeR2

/-! Rational opposite-grade trace duality for an actual weighted reversal
Hermitian form. Grade preservation and the two radicals are proved from the
matrix construction. The rational values embed to the original full matrix
trace, with no additional field trace. -/

noncomputable section
namespace Feit.QuadraticWeightedGradeTraceR2
open QuadraticFiniteFieldTraceOneR2 QuadraticFrobeniusDescentR2
open MatrixWeightTracePairingR2 WeightedHermitianGradeR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {n : Type*} [Fintype n] [DecidableEq n]
    (r : Equiv.Perm n) (c : n → K) (hr : Function.Involutive r)
    (w : n → ℤ) (hw : ∀ i, w (r i) = -w i) (d : ℤ)

/-- The actual skew-Hermitian vectors inside the same original weight grade. -/
def rationalGrade : Submodule F (grade K w d) :=
  skewSpace F (gradeAdjoint (sigma F K hquad) r c hr w hw d)

variable (hc : ∀ i, c i ≠ 0) (hσc : ∀ i, sigma F K hquad (c i) = c (r i))

include hc in
theorem trace_covariance (X : grade K w d) (Y : grade K w (-d)) :
    oppositePairing K w d (gradeAdjoint (sigma F K hquad) r c hr w hw d X)
      (gradeAdjoint (sigma F K hquad) r c hr w hw (-d) Y) =
        sigma F K hquad (oppositePairing K w d X Y) :=
  (grade_trace_covariance (sigma F K hquad) r c hr w hw d hc X Y).symm

/-- The actual F-valued restriction of the full matrix trace. -/
def tracePairing : rationalGrade F K hquad r c hr w hw d →ₗ[F]
    rationalGrade F K hquad r c hr w hw (-d) →ₗ[F] F :=
  QuadraticSkewPairingDescentR2.pairing F K hquad
    (gradeAdjoint (sigma F K hquad) r c hr w hw d)
    (gradeAdjoint (sigma F K hquad) r c hr w hw (-d))
    (oppositePairing K w d) (trace_covariance F K hquad r c hr w hw d hc)

@[simp] theorem algebraMap_tracePairing
    (X : rationalGrade F K hquad r c hr w hw d)
    (Y : rationalGrade F K hquad r c hr w hw (-d)) :
    algebraMap F K (tracePairing F K hquad r c hr w hw d hc X Y) =
      Matrix.trace (X.val.val * Y.val.val) :=
  QuadraticSkewPairingDescentR2.algebraMap_pairing F K hquad _ _ _ _ X Y

private theorem oppositePairing_flip_injective : Function.Injective (oppositePairing K w d).flip := by
  intro X Y hXY
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_opposite_mul_trace w d (X.val - Y.val)
    ((grade K w (-d)).sub_mem X.property Y.property)
  intro Z hZ
  have h := LinearMap.congr_fun hXY ⟨Z, hZ⟩
  change Matrix.trace (Z * X.val) = Matrix.trace (Z * Y.val) at h
  rw [mul_sub, Matrix.trace_sub, h, sub_self]

/-- Actual opposite homogeneous rational unitary grades pair perfectly.
No nondegeneracy, dimension equality, or scalar-extension conclusion is assumed. -/
def traceDualEquiv : rationalGrade F K hquad r c hr w hw d ≃ₗ[F]
    Module.Dual F (rationalGrade F K hquad r c hr w hw (-d)) :=
  QuadraticSkewPairingDescentR2.dualEquiv F K hquad
    (gradeAdjoint (sigma F K hquad) r c hr w hw d)
    (gradeAdjoint (sigma F K hquad) r c hr w hw (-d))
    (oppositePairing K w d) (trace_covariance F K hquad r c hr w hw d hc)
    (gradeAdjoint_involutive (sigma F K hquad) r c hr w hw (-d) hc
      (sigma_involutive F K hquad) hσc)
    (gradeAdjoint_semilinear (sigma F K hquad) r c hr w hw (-d))
    (gradeAdjoint_involutive (sigma F K hquad) r c hr w hw d hc
      (sigma_involutive F K hquad) hσc)
    (gradeAdjoint_semilinear (sigma F K hquad) r c hr w hw d)
    (oppositePairing_injective K w d) (oppositePairing_flip_injective K w d)

@[simp] theorem algebraMap_traceDualEquiv
    (X : rationalGrade F K hquad r c hr w hw d)
    (Y : rationalGrade F K hquad r c hr w hw (-d)) :
    algebraMap F K (traceDualEquiv F K hquad r c hr w hw d hc hσc X Y) =
      Matrix.trace (X.val.val * Y.val.val) :=
  algebraMap_tracePairing F K hquad r c hr w hw d hc X Y

end Feit.QuadraticWeightedGradeTraceR2
