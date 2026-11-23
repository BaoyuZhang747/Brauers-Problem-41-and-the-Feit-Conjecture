import Feit.SignedHermitianCoefficientRatiosR3
import Feit.CenteredInvertibleCentralizerR3
import Feit.CenteredUnitaryCoefficientGroupsR3

/-! A constructed block-scalar change of form from the coefficient-transformed
signed Hermitian form to the original one. Its orientation is T* H T = H^tau,
so conjugation v |-> T v T^-1 returns the transformed unitary group to the
original group. T commutes with the actual lowering operator and preserves
every grade and filtration. -/

noncomputable section
namespace Feit.CenteredHermitianFormCorrectionR3
open QuadraticFiniteFieldTraceOneR2 SignedHermitianCoefficientRatiosR3
open CenteredJordanSumR2 CenteredStringHermitianR2 CenteredUnitaryCayleyR2
open CenteredBlockScalarCentralizerR3 CenteredInvertibleCentralizerR3
open CenteredUnitaryCoefficientGroupsR3 WeightedMatrixFiltrationR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K)

def scaleUnit : (SourceMatrix K lengths)ˣ :=
  scalarUnit lengths (fun s => lengthScale F K hquad τ (lengths s))

theorem scaleUnit_val :
    (scaleUnit F K hquad lengths τ).val = Matrix.diagonal
      (fun i : Index lengths => (lengthScale F K hquad τ (lengths i.1) : K)) :=
  blockScalar_eq_diagonal lengths (fun s => (lengthScale F K hquad τ (lengths s) : K))

theorem scaleUnit_inv_val :
    ((scaleUnit F K hquad lengths τ)⁻¹).val = Matrix.diagonal
      (fun i : Index lengths => (((lengthScale F K hquad τ (lengths i.1))⁻¹ : Kˣ) : K)) :=
  blockScalar_eq_diagonal lengths
    (fun s => (((lengthScale F K hquad τ (lengths s))⁻¹ : Kˣ) : K))

/-- The constructed isometry has the orientation needed for T v T^-1. -/
theorem scaleUnit_gram :
    (((scaleUnit F K hquad lengths τ).val).map (sigma F K hquad)).transpose *
      hermitianForm F K hquad lengths * (scaleUnit F K hquad lengths τ).val =
        transformedForm F K hquad lengths τ := by
  rw [scaleUnit_val]
  have hdiag : ((Matrix.diagonal
      (fun i : Index lengths => (lengthScale F K hquad τ (lengths i.1) : K))).map
        (sigma F K hquad)).transpose = Matrix.diagonal
      (fun i : Index lengths => sigma F K hquad
        (lengthScale F K hquad τ (lengths i.1) : K)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.map_apply, if_true]
    · simp only [Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.map_apply,
        if_neg hij, if_neg (Ne.symm hij), map_zero]
  rw [hdiag]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, transformedForm,
    Matrix.map_apply, hermitianForm_apply]
  by_cases hij : reversal lengths i = j
  · subst j
    simp only [ite_true]
    exact entryCoefficient_scale F K hquad τ (lengths i.1) i.2
  · simp only [hij, if_false, mul_zero, zero_mul, map_zero]

theorem scaleUnit_commutes_shift :
    shiftOperator lengths K * (scaleUnit F K hquad lengths τ).val =
      (scaleUnit F K hquad lengths τ).val * shiftOperator lengths K :=
  blockScalar_commutes lengths (fun s => (lengthScale F K hquad τ (lengths s) : K))

def correction : MulAut (SourceMatrix K lengths)ˣ :=
  MulAut.conj (scaleUnit F K hquad lengths τ)

@[simp] theorem correction_val (u : (SourceMatrix K lengths)ˣ) :
    (correction F K hquad lengths τ u).val =
      (scaleUnit F K hquad lengths τ).val * u.val *
        ((scaleUnit F K hquad lengths τ)⁻¹).val := rfl

theorem conjugate_entry (X : SourceMatrix K lengths) (i j : Index lengths) :
    ((scaleUnit F K hquad lengths τ).val * X *
      ((scaleUnit F K hquad lengths τ)⁻¹).val) i j =
        (lengthScale F K hquad τ (lengths i.1) : K) * X i j *
          ((lengthScale F K hquad τ (lengths j.1))⁻¹ : Kˣ) := by
  rw [scaleUnit_val, scaleUnit_inv_val]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem conjugate_mem_filtration_iff (a : ℤ) (X : SourceMatrix K lengths) :
    (scaleUnit F K hquad lengths τ).val * X *
      ((scaleUnit F K hquad lengths τ)⁻¹).val ∈ filtration K (weights lengths) a ↔
        X ∈ filtration K (weights lengths) a := by
  constructor
  · intro h i j hij
    have he := h i j hij
    rw [conjugate_entry] at he
    simpa only [mul_eq_zero, Units.ne_zero, false_or, or_false] using he
  · intro h i j hij
    rw [conjugate_entry, h i j hij, mul_zero, zero_mul]

theorem conjugate_mem_grade_iff (a : ℤ) (X : SourceMatrix K lengths) :
    (scaleUnit F K hquad lengths τ).val * X *
      ((scaleUnit F K hquad lengths τ)⁻¹).val ∈
        MatrixWeightTracePairingR2.grade K (weights lengths) a ↔
          X ∈ MatrixWeightTracePairingR2.grade K (weights lengths) a := by
  constructor
  · intro h i j hij
    have he := h i j hij
    rw [conjugate_entry] at he
    simpa only [mul_eq_zero, Units.ne_zero, false_or, or_false] using he
  · intro h i j hij
    rw [conjugate_entry, h i j hij, mul_zero, zero_mul]

theorem correction_sub_one (u : (SourceMatrix K lengths)ˣ) :
    (correction F K hquad lengths τ u).val - 1 =
      (scaleUnit F K hquad lengths τ).val * (u.val - 1) *
        ((scaleUnit F K hquad lengths τ)⁻¹).val := by
  rw [correction_val, mul_sub, sub_mul, mul_one, Units.mul_inv]

theorem correction_trace (u : (SourceMatrix K lengths)ˣ) :
    Matrix.trace (shiftOperator lengths K *
      ((correction F K hquad lengths τ u).val - 1)) =
        Matrix.trace (shiftOperator lengths K * (u.val - 1)) := by
  rw [correction_sub_one, ← mul_assoc, ← mul_assoc, scaleUnit_commutes_shift,
    mul_assoc (scaleUnit F K hquad lengths τ).val, Matrix.trace_units_conj]

end Feit.CenteredHermitianFormCorrectionR3
