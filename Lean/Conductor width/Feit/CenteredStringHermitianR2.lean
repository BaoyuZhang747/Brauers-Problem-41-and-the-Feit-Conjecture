import Feit.WeightedHermitianGradeR2
import Feit.SignedHermitianStringCoefficientsR2
import Feit.CenteredJordanSumR2

/-! The actual signed/scaled anti-diagonal Hermitian form on a finite sum
of centered Jordan strings. Its coefficients are constructed in the genuine
quadratic finite field; the literal Jordan lowering operator is proved skew
Hermitian. This realizes unequal_staircases.tex:113--117, as used in the
uniform-staircase proof. All characteristics, including two, are allowed.
-/

noncomputable section
namespace Feit.CenteredStringHermitianR2
open QuadraticFiniteFieldTraceOneR2 SignedHermitianStringCoefficientsR2
open WeightedReversalHermitianR2 WeightedHermitianGradeR2 MatrixWeightTracePairingR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

/-- The actual adjoint on one centered string. -/
def stringAdjoint (d : ℕ) (X : Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K :=
  adjoint (sigma F K hquad) Fin.revPerm (entryCoefficient F K hquad d) X

theorem stringAdjoint_apply (d : ℕ) (X : Matrix (Fin d) (Fin d) K) (i j : Fin d) :
    stringAdjoint F K hquad d X i j =
      (entryCoefficient F K hquad d i.rev)⁻¹ *
        sigma F K hquad (X j.rev i.rev) * entryCoefficient F K hquad d j.rev :=
  adjoint_apply _ _ _ Fin.rev_involutive X i j

/-- The source's alternating anti-diagonal signs make the actual lowering
shift skew Hermitian; this is an entry calculation, not an assumption. -/
theorem string_shift_skew (d : ℕ) :
    stringAdjoint F K hquad d (JordanStringMatricesR2.shift K d) =
      -JordanStringMatricesR2.shift K d := by
  ext i j
  rw [stringAdjoint_apply]
  by_cases hij : i.val = j.val + 1
  · have hrev : j.rev.val = i.rev.val + 1 := by simp only [Fin.val_rev]; omega
    simp only [JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
      if_pos hrev, map_one, mul_one, Matrix.neg_apply, if_pos hij]
    rw [entryCoefficient_next F K hquad d i.rev j.rev hrev,
      mul_neg, inv_mul_cancel₀ (entryCoefficient_ne_zero F K hquad d i.rev)]
  · have hrev : j.rev.val ≠ i.rev.val + 1 := by simp only [Fin.val_rev]; omega
    simp only [JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
      if_neg hij, if_neg hrev, map_zero, mul_zero, zero_mul, Matrix.neg_apply, neg_zero]

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- Reverse each actual string, without permuting distinct strings. -/
def reversal : Equiv.Perm (CenteredJordanSumR2.Index lengths) :=
  Equiv.sigmaCongrRight fun s => (Fin.revPerm : Equiv.Perm (Fin (lengths s)))

omit [Fintype S] [DecidableEq S] in
@[simp] theorem reversal_apply (s : S) (i : Fin (lengths s)) :
    reversal lengths ⟨s, i⟩ = ⟨s, i.rev⟩ := rfl

omit [Fintype S] [DecidableEq S] in
theorem reversal_involutive : Function.Involutive (reversal lengths) := by
  rintro ⟨s, i⟩
  change (⟨s, i.rev.rev⟩ : CenteredJordanSumR2.Index lengths) = ⟨s, i⟩
  rw [Fin.rev_rev]

omit [Fintype S] [DecidableEq S] in
theorem weights_reversal (i : CenteredJordanSumR2.Index lengths) :
    CenteredJordanSumR2.weights lengths (reversal lengths i) =
      -CenteredJordanSumR2.weights lengths i :=
  CenteredJordanStringsR2.weight_rev (lengths i.1) i.2

/-- Exactly c_d times (-1)^i on each source string. -/
def coefficients (i : CenteredJordanSumR2.Index lengths) : K :=
  entryCoefficient F K hquad (lengths i.1) i.2

omit [Fintype S] [DecidableEq S] in
theorem coefficients_ne_zero (i : CenteredJordanSumR2.Index lengths) :
    coefficients F K hquad lengths i ≠ 0 :=
  entryCoefficient_ne_zero F K hquad (lengths i.1) i.2

omit [Fintype S] [DecidableEq S] in
theorem coefficients_sigma (i : CenteredJordanSumR2.Index lengths) :
    sigma F K hquad (coefficients F K hquad lengths i) =
      coefficients F K hquad lengths (reversal lengths i) :=
  entryCoefficient_sigma F K hquad (lengths i.1) i.2

/-- The literal source Hermitian matrix, including its signs and scales. -/
def hermitianForm : Matrix (CenteredJordanSumR2.Index lengths)
    (CenteredJordanSumR2.Index lengths) K :=
  formMatrix (reversal lengths) (coefficients F K hquad lengths)

theorem hermitianForm_apply (i j : CenteredJordanSumR2.Index lengths) :
    hermitianForm F K hquad lengths i j =
      if reversal lengths i = j then coefficients F K hquad lengths i else 0 := by
  simp [hermitianForm, formMatrix, reversalMatrix, Matrix.diagonal_mul,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

theorem hermitianForm_hermitian :
    ((hermitianForm F K hquad lengths).map (sigma F K hquad)).transpose =
      hermitianForm F K hquad lengths :=
  form_hermitian (sigma F K hquad) (reversal lengths) (coefficients F K hquad lengths)
    (reversal_involutive lengths) (coefficients_sigma F K hquad lengths)

theorem hermitianForm_inverse :
    (hermitianForm F K hquad lengths)⁻¹ =
      inverseFormMatrix (reversal lengths) (coefficients F K hquad lengths) :=
  form_inverse (reversal lengths) (coefficients F K hquad lengths)
    (reversal_involutive lengths) (coefficients_ne_zero F K hquad lengths)

theorem hermitianForm_mul_inverse :
    hermitianForm F K hquad lengths * (hermitianForm F K hquad lengths)⁻¹ = 1 := by
  rw [hermitianForm_inverse]
  exact form_mul_inverse (reversal lengths) (coefficients F K hquad lengths)
    (reversal_involutive lengths) (coefficients_ne_zero F K hquad lengths)

/-- The adjoint is constructed from this exact source form. -/
def sourceAdjoint (X : Matrix (CenteredJordanSumR2.Index lengths)
    (CenteredJordanSumR2.Index lengths) K) :=
  adjoint (sigma F K hquad) (reversal lengths) (coefficients F K hquad lengths) X

theorem sourceAdjoint_formula (X : Matrix (CenteredJordanSumR2.Index lengths)
    (CenteredJordanSumR2.Index lengths) K) :
    sourceAdjoint F K hquad lengths X = (hermitianForm F K hquad lengths)⁻¹ *
      (X.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths :=
  adjoint_eq_conjugation _ _ _ (reversal_involutive lengths)
    (coefficients_ne_zero F K hquad lengths) X

theorem sourceAdjoint_involutive : Function.Involutive (sourceAdjoint F K hquad lengths) :=
  adjoint_involutive _ _ _ (reversal_involutive lengths)
    (coefficients_ne_zero F K hquad lengths) (sigma_involutive F K hquad)
    (coefficients_sigma F K hquad lengths)

/-- The full actual block-diagonal lowering operator is skew for the
constructed signed/scaled form, with no condition on the lengths modulo p. -/
theorem source_shift_skew :
    sourceAdjoint F K hquad lengths (CenteredJordanSumR2.shiftOperator lengths K) =
      -CenteredJordanSumR2.shiftOperator lengths K := by
  ext ⟨s, i⟩ ⟨t, j⟩
  rw [sourceAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths)]
  by_cases hst : s = t
  · subst t
    simp only [reversal_apply, coefficients, CenteredJordanSumR2.shiftOperator,
      Matrix.blockDiagonal'_apply_eq, Matrix.neg_apply]
    exact (stringAdjoint_apply F K hquad (lengths s) _ i j).symm.trans
      (congrArg (fun X => X i j) (string_shift_skew F K hquad (lengths s)))
  · simp only [reversal_apply, CenteredJordanSumR2.shiftOperator,
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift K (lengths s))
        j.rev i.rev (Ne.symm hst),
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift K (lengths s))
        i j hst, Matrix.neg_apply,
      map_zero, mul_zero, zero_mul, neg_zero]

/-- Each actual grade carries the rational-form adjoint as an F-linear map. -/
def sourceGradeAdjoint (d : ℤ) :
    grade K (CenteredJordanSumR2.weights lengths) d →ₗ[F]
      grade K (CenteredJordanSumR2.weights lengths) d :=
  gradeAdjoint (sigma F K hquad) (reversal lengths) (coefficients F K hquad lengths)
    (reversal_involutive lengths) (CenteredJordanSumR2.weights lengths) (weights_reversal lengths) d

theorem sourceGradeAdjoint_involutive (d : ℤ) :
    Function.Involutive (sourceGradeAdjoint F K hquad lengths d) :=
  gradeAdjoint_involutive _ _ _ _ _ _ _ (coefficients_ne_zero F K hquad lengths)
    (sigma_involutive F K hquad) (coefficients_sigma F K hquad lengths)

theorem sourceGradeAdjoint_semilinear (d : ℤ) (a : K)
    (X : grade K (CenteredJordanSumR2.weights lengths) d) :
    sourceGradeAdjoint F K hquad lengths d (a • X) =
      sigma F K hquad a • sourceGradeAdjoint F K hquad lengths d X :=
  gradeAdjoint_semilinear _ _ _ _ _ _ _ a X

theorem source_trace_covariance (d : ℤ)
    (X : grade K (CenteredJordanSumR2.weights lengths) d)
    (Y : grade K (CenteredJordanSumR2.weights lengths) (-d)) :
    sigma F K hquad (Matrix.trace (X.val * Y.val)) =
      Matrix.trace ((sourceGradeAdjoint F K hquad lengths d X).val *
        (sourceGradeAdjoint F K hquad lengths (-d) Y).val) :=
  grade_trace_covariance _ _ _ _ _ _ _ (coefficients_ne_zero F K hquad lengths) X Y

end Feit.CenteredStringHermitianR2
