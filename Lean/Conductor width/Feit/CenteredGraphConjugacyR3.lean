import Feit.CenteredStringHermitianR2

/-! The explicit reversal with alternating signs from
`uniform_staircases.tex:236--239`. This is an actual invertible matrix over
any field, including characteristic two. It conjugates the negative
transpose Jordan covector and the reversed integer grading back to the
original datum. It does not assert rational conjugacy in a unitary group
or any algebraic connectedness or Lang theorem. -/

noncomputable section
namespace Feit.CenteredGraphConjugacyR3
open CenteredJordanSumR2 CenteredStringHermitianR2 WeightedReversalHermitianR2

variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]
variable (lengths : S → ℕ)

def signs (i : Index lengths) : K := (-1 : K) ^ i.2.val

omit [Fintype S] [DecidableEq S] in
theorem signs_ne_zero (i : Index lengths) : signs (K := K) lengths i ≠ 0 := by
  simp [signs]

omit [Fintype S] [DecidableEq S] in
theorem signs_next (s : S) (i j : Fin (lengths s)) (h : j.val = i.val + 1) :
    signs (K := K) lengths ⟨s,j⟩ = -signs (K := K) lengths ⟨s,i⟩ := by
  simp [signs, h, pow_succ]

/-- The inverse of the signed reversal matrix, with its two inverse
identities already proved over an arbitrary field. -/
def graphUnit : (Matrix (Index lengths) (Index lengths) K)ˣ where
  val := inverseFormMatrix (reversal lengths) (signs lengths)
  inv := formMatrix (reversal lengths) (signs lengths)
  val_inv := inverse_mul_form _ _ (reversal_involutive lengths) (signs_ne_zero lengths)
  inv_val := form_mul_inverse _ _ (reversal_involutive lengths) (signs_ne_zero lengths)

theorem graph_adjoint_shift :
    adjoint (AlgEquiv.refl : K ≃ₐ[K] K) (reversal lengths) (signs lengths)
      (shiftOperator lengths K) = -shiftOperator lengths K := by
  ext ⟨s,i⟩ ⟨t,j⟩
  rw [adjoint_apply _ _ _ (reversal_involutive lengths)]
  by_cases hst : s = t
  · subst t
    simp only [reversal_apply, shiftOperator, Matrix.blockDiagonal'_apply_eq,
      AlgEquiv.coe_refl, id_eq, Matrix.neg_apply]
    by_cases hij : i.val = j.val + 1
    · have hrev : j.rev.val = i.rev.val + 1 := by simp only [Fin.val_rev]; omega
      simp only [JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
        if_pos hrev, if_pos hij, mul_one]
      rw [signs_next lengths s i.rev j.rev hrev, mul_neg,
        inv_mul_cancel₀ (signs_ne_zero (K := K) lengths ⟨s,i.rev⟩)]
    · have hrev : j.rev.val ≠ i.rev.val + 1 := by simp only [Fin.val_rev]; omega
      simp only [JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
        if_neg hij, if_neg hrev, mul_zero, zero_mul, neg_zero]
  · simp only [reversal_apply, shiftOperator,
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift K (lengths s))
        j.rev i.rev (Ne.symm hst),
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift K (lengths s))
        i j hst, AlgEquiv.coe_refl, id_eq, Matrix.neg_apply, mul_zero, zero_mul, neg_zero]

/-- A literal witness to the source's geometric conjugacy of covectors. -/
theorem graph_conjugates_shift :
    (graphUnit (K := K) lengths).val * (-(shiftOperator lengths K).transpose) *
      (graphUnit (K := K) lengths).inv = shiftOperator lengths K := by
  have h := graph_adjoint_shift (K := K) lengths
  simp only [adjoint, AlgEquiv.coe_refl, Matrix.map_id] at h
  change inverseFormMatrix (reversal lengths) (signs lengths) *
    (-(shiftOperator lengths K).transpose) * formMatrix (reversal lengths) (signs lengths) = _
  rw [mul_neg, neg_mul, h, neg_neg]

/-- Integer grading projectors retain the actual weights, even if distinct
weights have the same value on the finite field's multiplicative group. -/
def weightProjector (a : ℤ) : Matrix (Index lengths) (Index lengths) K :=
  Matrix.diagonal fun i => if weights lengths i = a then 1 else 0

theorem graph_conjugates_weightProjector (a : ℤ) :
    (graphUnit (K := K) lengths).val * weightProjector lengths a *
      (graphUnit (K := K) lengths).inv = weightProjector lengths (-a) := by
  have heq : weightProjector (K := K) lengths a =
      ((weightProjector (K := K) lengths a).map (AlgEquiv.refl : K ≃ₐ[K] K)).transpose := by
    simp [weightProjector]
  change inverseFormMatrix _ _ * weightProjector lengths a * formMatrix _ _ = _
  rw [heq]
  change adjoint (AlgEquiv.refl : K ≃ₐ[K] K) _ _ _ = _
  ext i j
  rw [adjoint_apply _ _ _ (reversal_involutive lengths)]
  by_cases hij : i = j
  · subst j
    simp only [weightProjector, Matrix.diagonal_apply_eq, AlgEquiv.coe_refl, id_eq,
      weights_reversal]
    by_cases h : weights lengths i = -a
    · have h' : -weights lengths i = a := by omega
      simp only [if_pos h, if_pos h', mul_one]
      exact inv_mul_cancel₀ (signs_ne_zero (K := K) lengths (reversal lengths i))
    · have h' : -weights lengths i ≠ a := by omega
      simp only [if_neg h, if_neg h', mul_zero, zero_mul]
  · have hrev : reversal lengths j ≠ reversal lengths i := by
      intro h
      exact hij ((reversal lengths).injective h).symm
    simp only [weightProjector, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ hrev, AlgEquiv.coe_refl, id_eq, mul_zero, zero_mul]

end Feit.CenteredGraphConjugacyR3
