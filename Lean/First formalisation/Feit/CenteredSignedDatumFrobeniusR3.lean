import Feit.GradedMatrixDatumGraphR3
import Feit.CenteredDatumFrobeniusR3
import Feit.CenteredScalarTorusFrobeniusR3

/-! The exact signed centered-string form fixes the actual graded Jordan
datum under the form-twisted Frobenius action. The form is also transported
along a genuine field embedding; the coefficient automorphism on that
larger field need not have order two. -/

noncomputable section
namespace Feit.CenteredSignedDatumFrobeniusR3
open GradedMatrixDatumActionR3 GradedMatrixDatumGraphR3
open CenteredJordanSumR2 CenteredStringHermitianR2
open CenteredUnitaryDatumCorrectionR3 WeightedReversalHermitianR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual signed Hermitian Gram matrix, as a genuine matrix unit. -/
def hermitianUnit : (Matrix (Index lengths) (Index lengths) K)ˣ where
  val := hermitianForm F K hquad lengths
  inv := (hermitianForm F K hquad lengths)⁻¹
  val_inv := hermitianForm_mul_inverse F K hquad lengths
  inv_val := CenteredUnitaryCayleyR2.hermitianForm_inverse_mul F K hquad lengths

theorem adjoint_weightProjector (a : ℤ) :
    sourceAdjoint F K hquad lengths (weightProjector K (Index lengths) (weights lengths) a) =
      weightProjector K (Index lengths) (weights lengths) (-a) := by
  ext i j
  rw [sourceAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths)]
  by_cases hij : i = j
  · subst j
    simp only [weightProjector, Matrix.diagonal_apply_eq, weights_reversal]
    by_cases h : weights lengths i = -a
    · have h' : -weights lengths i = a := by omega
      simp only [if_pos h, if_pos h', map_one, mul_one]
      exact inv_mul_cancel₀ (coefficients_ne_zero F K hquad lengths (reversal lengths i))
    · have h' : -weights lengths i ≠ a := by omega
      simp only [if_neg h, if_neg h', map_zero, mul_zero, zero_mul]
  · have hrev : reversal lengths j ≠ reversal lengths i := by
      intro h
      exact hij ((reversal lengths).injective h).symm
    simp only [weightProjector, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ hrev, map_zero, mul_zero, zero_mul]

theorem hermitian_conjugates_projector (a : ℤ) :
    (hermitianUnit F K hquad lengths).inv *
      (weightProjector K (Index lengths) (weights lengths) a).transpose *
      (hermitianUnit F K hquad lengths).val =
        weightProjector K (Index lengths) (weights lengths) (-a) := by
  have h := adjoint_weightProjector F K hquad lengths a
  rw [sourceAdjoint_formula] at h
  have he := GradedMatrixDatumFrobeniusR3.coefficients_weightProjector
    (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv (weights lengths) a
  change ((weightProjector K (Index lengths) (weights lengths) a).map
    (QuadraticFiniteFieldTraceOneR2.sigma F K hquad)) = _ at he
  rw [he] at h
  exact h

theorem hermitian_conjugates_shift :
    (hermitianUnit F K hquad lengths).inv * (-(shiftOperator lengths K).transpose) *
      (hermitianUnit F K hquad lengths).val = shiftOperator lengths K := by
  have h := source_shift_skew F K hquad lengths
  rw [sourceAdjoint_formula] at h
  have he := CenteredDatumFrobeniusR3.coefficients_shiftOperator
    (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv lengths
  change (shiftOperator lengths K).map (QuadraticFiniteFieldTraceOneR2.sigma F K hquad) = _ at he
  rw [he] at h
  change (hermitianForm F K hquad lengths)⁻¹ * (-(shiftOperator lengths K).transpose) *
    hermitianForm F K hquad lengths = _
  rw [mul_neg, neg_mul, h, neg_neg]

variable {L : Type*} [Field L]

/-- The same actual signed form after a field embedding, not a newly
chosen or assumed form on the larger coefficient field. -/
def extendedHermitianUnit (f : K →+* L) : (Matrix (Index lengths) (Index lengths) L)ˣ :=
  Units.map f.mapMatrix.toMonoidHom (hermitianUnit F K hquad lengths)

omit [Fintype S] in
theorem map_weightProjector (f : K →+* L) (a : ℤ) :
    (weightProjector K (Index lengths) (weights lengths) a).map f =
      weightProjector L (Index lengths) (weights lengths) a := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.map_apply, weightProjector, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [weightProjector, hij]

omit [Fintype S] in
theorem map_shiftOperator (f : K →+* L) :
    (shiftOperator lengths K).map f = shiftOperator lengths L := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst t
    simp only [Matrix.map_apply, shiftOperator, Matrix.blockDiagonal'_apply_eq,
      JordanStringMatricesR2.shift, JordanStringMatricesR2.translation]
    split_ifs <;> simp
  · simp only [Matrix.map_apply, shiftOperator,
      Matrix.blockDiagonal'_apply_ne (fun r : S => JordanStringMatricesR2.shift K (lengths r)) i j hst,
      Matrix.blockDiagonal'_apply_ne (fun r : S => JordanStringMatricesR2.shift L (lengths r)) i j hst,
      map_zero]

theorem extended_conjugates_projector (f : K →+* L) (a : ℤ) :
    (extendedHermitianUnit F K hquad lengths f).inv *
      (weightProjector L (Index lengths) (weights lengths) a).transpose *
      (extendedHermitianUnit F K hquad lengths f).val =
        weightProjector L (Index lengths) (weights lengths) (-a) := by
  have h := congrArg (fun X : Matrix (Index lengths) (Index lengths) K => X.map f)
    (hermitian_conjugates_projector F K hquad lengths a)
  change ((hermitianUnit F K hquad lengths).inv.map f) * _ *
    ((hermitianUnit F K hquad lengths).val.map f) = _
  simpa only [Matrix.map_mul, Matrix.transpose_map, map_weightProjector] using h

theorem extended_conjugates_shift (f : K →+* L) :
    (extendedHermitianUnit F K hquad lengths f).inv * (-(shiftOperator lengths L).transpose) *
      (extendedHermitianUnit F K hquad lengths f).val = shiftOperator lengths L := by
  have h := congrArg (fun X : Matrix (Index lengths) (Index lengths) K => X.map f)
    (hermitian_conjugates_shift F K hquad lengths)
  change ((hermitianUnit F K hquad lengths).inv.map f) * _ *
    ((hermitianUnit F K hquad lengths).val.map f) = _
  simpa only [Matrix.map_mul, Matrix.map_neg _ (map_neg f), Matrix.transpose_map,
    map_shiftOperator] using h

omit [Fintype S] [DecidableEq S] in
theorem extendedCoefficients_ne_zero (f : K →+* L) (i : Index lengths) :
    f (CenteredStringHermitianR2.coefficients F K hquad lengths i) ≠ 0 := by
  intro h
  exact coefficients_ne_zero F K hquad lengths i (f.injective (h.trans f.map_zero.symm))

/-- Agreement with the same literal form unit used by the proved scalar
centralizer Frobenius calculation. -/
theorem extendedHermitianUnit_eq_formUnit (f : K →+* L) :
    extendedHermitianUnit F K hquad lengths f =
      CenteredScalarTorusFrobeniusR3.formUnit lengths
        (fun i => f (CenteredStringHermitianR2.coefficients F K hquad lengths i))
        (extendedCoefficients_ne_zero F K hquad lengths f) := by
  apply Units.ext
  ext i j
  change f (hermitianForm F K hquad lengths i j) =
    formMatrix (reversal lengths)
      (fun i => f (CenteredStringHermitianR2.coefficients F K hquad lengths i)) i j
  rw [hermitianForm_apply]
  by_cases h : reversal lengths i = j
  · simp [h, formMatrix, reversalMatrix, Matrix.diagonal_mul,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · have h' : j ≠ reversal lengths i := Ne.symm h
    simp [h, h', formMatrix, reversalMatrix, Matrix.diagonal_mul,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Actual fixedness for arbitrary coefficient automorphisms on the larger
field, including q-power Frobenius on an algebraic closure. -/
theorem twisted_sourceDatum (f : K →+* L) (σ : L ≃+* L) :
    twisted σ (extendedHermitianUnit F K hquad lengths f) (sourceDatum L lengths) =
      sourceDatum L lengths := by
  apply Datum.ext
  · funext a
    rw [twisted_projectors]
    change (extendedHermitianUnit F K hquad lengths f).inv *
      ((weightProjector L (Index lengths) (weights lengths) (-a)).map σ).transpose *
      (extendedHermitianUnit F K hquad lengths f).val =
        weightProjector L (Index lengths) (weights lengths) a
    rw [GradedMatrixDatumFrobeniusR3.coefficients_weightProjector]
    simpa only [neg_neg] using extended_conjugates_projector F K hquad lengths f (-a)
  · rw [twisted_operator]
    change (extendedHermitianUnit F K hquad lengths f).inv *
      (-((shiftOperator lengths L).map σ).transpose) *
      (extendedHermitianUnit F K hquad lengths f).val = shiftOperator lengths L
    rw [CenteredDatumFrobeniusR3.coefficients_shiftOperator]
    exact extended_conjugates_shift F K hquad lengths f

end Feit.CenteredSignedDatumFrobeniusR3
