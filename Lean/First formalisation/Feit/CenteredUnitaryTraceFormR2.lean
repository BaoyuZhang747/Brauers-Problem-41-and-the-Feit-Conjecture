import Feit.QuadraticWeightedGradeTraceR2
import Feit.CenteredStringHermitianR2
import Feit.CenteredJordanCommutatorFormR2

/-! The actual rational unitary trace forms on centered Jordan strings.
The signed Hermitian form, its grade-preserving adjoint, the skew lowering
operator, and the matrix pairings are all constructed in the dependencies.
No extra field trace is taken; characteristic two is included. -/

noncomputable section
namespace Feit.CenteredUnitaryTraceFormR2
open QuadraticFiniteFieldTraceOneR2 QuadraticFrobeniusDescentR2
open MatrixWeightTracePairingR2 CenteredStringHermitianR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual rational skew form of each original centered weight grade. -/
def rationalGrade (d : ℤ) : Submodule F (grade K (CenteredJordanSumR2.weights lengths) d) :=
  skewSpace F (sourceGradeAdjoint F K hquad lengths d)

/-- Opposite rational unitary grades are genuinely dual under matrix trace. -/
def traceDualEquiv (d : ℤ) : rationalGrade F K hquad lengths d ≃ₗ[F]
    Module.Dual F (rationalGrade F K hquad lengths (-d)) :=
  QuadraticWeightedGradeTraceR2.traceDualEquiv F K hquad
    (reversal lengths) (coefficients F K hquad lengths) (reversal_involutive lengths)
    (CenteredJordanSumR2.weights lengths) (weights_reversal lengths) d
    (coefficients_ne_zero F K hquad lengths) (coefficients_sigma F K hquad lengths)

@[simp] theorem algebraMap_traceDualEquiv (d : ℤ)
    (X : rationalGrade F K hquad lengths d) (Y : rationalGrade F K hquad lengths (-d)) :
    algebraMap F K (traceDualEquiv F K hquad lengths d X Y) =
      Matrix.trace (X.val.val * Y.val.val) :=
  QuadraticWeightedGradeTraceR2.algebraMap_traceDualEquiv F K hquad
    (reversal lengths) (coefficients F K hquad lengths) (reversal_involutive lengths)
    (CenteredJordanSumR2.weights lengths) (weights_reversal lengths) d
    (coefficients_ne_zero F K hquad lengths) (coefficients_sigma F K hquad lengths) X Y

/-- The original lowering operator, in the actual rational grade minus two. -/
def rationalShift : rationalGrade F K hquad lengths (-2) :=
  ⟨⟨CenteredJordanSumR2.shiftOperator lengths K,
      CenteredJordanSumR2.shiftOperator_mem_grade lengths K⟩, by
    apply Subtype.ext
    exact source_shift_skew F K hquad lengths⟩

/-- The F-valued functional used for the source degree-two trace character. -/
def traceAgainstShift : rationalGrade F K hquad lengths 2 →ₗ[F] F :=
  traceDualEquiv F K hquad lengths (-2) (rationalShift F K hquad lengths)

@[simp] theorem algebraMap_traceAgainstShift (X : rationalGrade F K hquad lengths 2) :
    algebraMap F K (traceAgainstShift F K hquad lengths X) =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * X.val.val) :=
  algebraMap_traceDualEquiv F K hquad lengths (-2) (rationalShift F K hquad lengths) X

/-- The actual commutator form is compatible with the signed source adjoint.
The sign comes from the proved skewness of the literal lowering operator. -/
theorem commutator_covariance
    (X Y : grade K (CenteredJordanSumR2.weights lengths) 1) :
    CenteredJordanSumR2.commutatorForm lengths K
        (sourceGradeAdjoint F K hquad lengths 1 X)
        (sourceGradeAdjoint F K hquad lengths 1 Y) =
      sigma F K hquad (CenteredJordanSumR2.commutatorForm lengths K X Y) := by
  let σ := sigma F K hquad
  let r := reversal lengths
  let c := coefficients F K hquad lengths
  let D := CenteredJordanSumR2.shiftOperator lengths K
  have hr : Function.Involutive r := reversal_involutive lengths
  have hc : ∀ i, c i ≠ 0 := coefficients_ne_zero F K hquad lengths
  have hD : WeightedReversalHermitianR2.adjoint σ r c D = -D :=
    source_shift_skew F K hquad lengths
  have hbracket : WeightedReversalHermitianR2.adjoint σ r c (X.val * Y.val - Y.val * X.val) =
      WeightedReversalHermitianR2.adjoint σ r c Y.val *
          WeightedReversalHermitianR2.adjoint σ r c X.val -
        WeightedReversalHermitianR2.adjoint σ r c X.val *
          WeightedReversalHermitianR2.adjoint σ r c Y.val := by
    change WeightedHermitianGradeR2.adjointLinear σ r c hr
      (X.val * Y.val - Y.val * X.val) = _
    rw [map_sub]
    exact congrArg₂ (· - ·)
      (WeightedReversalHermitianR2.adjoint_mul σ r c hr hc X.val Y.val)
      (WeightedReversalHermitianR2.adjoint_mul σ r c hr hc Y.val X.val)
  simp only [CenteredJordanSumR2.commutatorForm_apply]
  symm
  change σ (Matrix.trace (D * (X.val * Y.val - Y.val * X.val))) = _
  rw [WeightedReversalHermitianR2.trace_covariance σ r c hr hc, hbracket, hD,
    Matrix.trace_mul_comm]
  congr 1
  change -D * (WeightedReversalHermitianR2.adjoint σ r c Y.val *
      WeightedReversalHermitianR2.adjoint σ r c X.val -
      WeightedReversalHermitianR2.adjoint σ r c X.val *
      WeightedReversalHermitianR2.adjoint σ r c Y.val) =
    D * (WeightedReversalHermitianR2.adjoint σ r c X.val *
      WeightedReversalHermitianR2.adjoint σ r c Y.val -
      WeightedReversalHermitianR2.adjoint σ r c Y.val *
      WeightedReversalHermitianR2.adjoint σ r c X.val)
  simp only [mul_sub, neg_mul]
  abel

/-- The source grade-one alternating form, descended without changing trace. -/
def commutatorForm : LinearMap.BilinForm F (rationalGrade F K hquad lengths 1) :=
  QuadraticSkewPairingDescentR2.pairing F K hquad
    (sourceGradeAdjoint F K hquad lengths 1) (sourceGradeAdjoint F K hquad lengths 1)
    (CenteredJordanSumR2.commutatorForm lengths K) (commutator_covariance F K hquad lengths)

@[simp] theorem algebraMap_commutatorForm
    (X Y : rationalGrade F K hquad lengths 1) :
    algebraMap F K (commutatorForm F K hquad lengths X Y) =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K *
        (X.val.val * Y.val.val - Y.val.val * X.val.val)) := by
  rw [← CenteredJordanSumR2.commutatorForm_apply]
  exact QuadraticSkewPairingDescentR2.algebraMap_pairing F K hquad _ _ _ _ X Y

/-- Alternation follows from the actual bracket [X,X]=0, also in characteristic two. -/
theorem commutatorForm_isAlt : (commutatorForm F K hquad lengths).IsAlt := by
  intro X
  apply (algebraMap F K).injective
  simp only [algebraMap_commutatorForm, sub_self, mul_zero, Matrix.trace_zero, map_zero]

/-- The actual source grade-one form gives a perfect rational duality. -/
def commutatorDualEquiv : rationalGrade F K hquad lengths 1 ≃ₗ[F]
    Module.Dual F (rationalGrade F K hquad lengths 1) :=
  QuadraticSkewPairingDescentR2.dualEquiv F K hquad
    (sourceGradeAdjoint F K hquad lengths 1) (sourceGradeAdjoint F K hquad lengths 1)
    (CenteredJordanSumR2.commutatorForm lengths K) (commutator_covariance F K hquad lengths)
    (sourceGradeAdjoint_involutive F K hquad lengths 1)
    (sourceGradeAdjoint_semilinear F K hquad lengths 1)
    (sourceGradeAdjoint_involutive F K hquad lengths 1)
    (sourceGradeAdjoint_semilinear F K hquad lengths 1)
    (CenteredJordanSumR2.commutatorDualEquiv lengths K).injective
    ((CenteredJordanSumR2.commutatorForm lengths K).flip.toDual
      (CenteredJordanSumR2.commutatorForm_nondegenerate lengths K).flip).injective

@[simp] theorem algebraMap_commutatorDualEquiv
    (X Y : rationalGrade F K hquad lengths 1) :
    algebraMap F K (commutatorDualEquiv F K hquad lengths X Y) =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K *
        (X.val.val * Y.val.val - Y.val.val * X.val.val)) :=
  algebraMap_commutatorForm F K hquad lengths X Y

theorem commutatorForm_nondegenerate : (commutatorForm F K hquad lengths).Nondegenerate := by
  have hleft : (commutatorForm F K hquad lengths).SeparatingLeft := by
    intro X hX
    apply (commutatorDualEquiv F K hquad lengths).injective
    ext Y
    change commutatorForm F K hquad lengths X Y = commutatorForm F K hquad lengths 0 Y
    simpa only [map_zero, LinearMap.zero_apply] using hX Y
  refine ⟨hleft, ?_⟩
  intro Y hY
  apply hleft Y
  intro X
  rw [← (commutatorForm_isAlt F K hquad lengths).neg_eq X Y, hY X, neg_zero]

end Feit.CenteredUnitaryTraceFormR2
