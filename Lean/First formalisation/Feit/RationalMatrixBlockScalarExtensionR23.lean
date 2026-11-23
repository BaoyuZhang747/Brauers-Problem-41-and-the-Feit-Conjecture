import Feit.MatrixComponentScalarExtensionR19

/-! Every rational matrix block has its literal value after scalar extension.
The inverse preimage is derived from the SAME unit's fourth-power identity;
neither an inverse matrix nor a new decomposition is selected. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.RationalMatrixBlockScalarExtensionR23
open StandardMatrixProductCornerR2

variable (K : Type*) [Field K] [CharZero K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

theorem rational_block {R A : Type*} [Semiring R] [Algebra ℚ R]
    [Semiring A] [Algebra K A]
    (eR : R ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
    (alpha : K ⊗[ℚ] R ≃ₐ[K] A) (i : ι)
    (b0 : Matrix (n i) (n i) ℚ) :
    ((RationalMatrixBaseChangeR2.splitBaseChange K n eR).symm.trans alpha)
        (Pi.single i (b0.map (algebraMap ℚ K))) =
      alpha (1 ⊗ₜ[ℚ] eR.symm (Pi.single i b0)) := by
  have h : RationalMatrixBaseChangeR2.splitBaseChange K n eR
      (1 ⊗ₜ[ℚ] eR.symm (Pi.single i b0)) =
        Pi.single i (b0.map (algebraMap ℚ K)) := by
    funext j
    rw [RationalMatrixBaseChangeR2.splitBaseChange_tmul,
      eR.apply_symm_apply, one_smul]
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, Ne.symm hj]
  change alpha ((RationalMatrixBaseChangeR2.splitBaseChange K n eR).symm
    (Pi.single i (b0.map (algebraMap ℚ K)))) = _
  apply congrArg alpha
  apply (RationalMatrixBaseChangeR2.splitBaseChange K n eR).injective
  rw [AlgEquiv.apply_symm_apply]
  exact h.symm

theorem rational_block_comparison (L : Type*) [Field L] [CharZero L] [Algebra K L]
    {R A AC : Type*} [Semiring R] [Algebra ℚ R]
    [Semiring A] [Algebra K A] [Semiring AC] [Algebra L AC]
    (eR : R ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
    (alpha : K ⊗[ℚ] R ≃ₐ[K] A) (alphaC : L ⊗[ℚ] R ≃ₐ[L] AC)
    (cmp : L ⊗[K] A ≃ₐ[L] AC)
    (hsquare : ∀ x : R, cmp (1 ⊗ₜ[K] alpha (1 ⊗ₜ[ℚ] x)) =
      alphaC (1 ⊗ₜ[ℚ] x)) (i : ι) (b0 : Matrix (n i) (n i) ℚ) :
    cmp (1 ⊗ₜ[K]
      ((RationalMatrixBaseChangeR2.splitBaseChange K n eR).symm.trans alpha)
        (Pi.single i (b0.map (algebraMap ℚ K)))) =
      ((RationalMatrixBaseChangeR2.splitBaseChange L n eR).symm.trans alphaC)
        (Pi.single i (b0.map (algebraMap ℚ L))) := by
  rw [rational_block, rational_block]
  exact hsquare (eR.symm (Pi.single i b0))

theorem inverse_eq_rational_cube {d : Type*} [Fintype d] [DecidableEq d]
    (B : (Matrix d d K)ˣ) (b0 : Matrix d d ℚ)
    (hB : B.val = b0.map (algebraMap ℚ K)) (hfour : B ^ 4 = 1) :
    B.inv = (b0 ^ 3).map (algebraMap ℚ K) := by
  have hi : B⁻¹ = B ^ 3 := inv_eq_of_mul_eq_one_right (by
    calc
      B * B ^ 3 = B ^ 4 := (pow_succ' B 3).symm
      _ = 1 := hfour)
  have hv : B.inv = B.val ^ 3 := by
    simpa only [Units.inv_eq_val_inv, Units.val_pow_eq_pow_val] using
      congrArg (fun U : (Matrix d d K)ˣ => U.val) hi
  rw [hv, hB]
  exact (Matrix.map_pow b0 (algebraMap ℚ K) 3).symm

theorem rational_matrix_map (L : Type*) [Field L] [CharZero L] [Algebra K L]
    {d : Type*} (b0 : Matrix d d ℚ) :
    (b0.map (algebraMap ℚ K)).map (algebraMap K L) =
      b0.map (algebraMap ℚ L) := by
  funext i j
  change algebraMap K L (algebraMap ℚ K (b0 i j)) = algebraMap ℚ L (b0 i j)
  rw [eq_ratCast (algebraMap ℚ K), map_ratCast, eq_ratCast (algebraMap ℚ L)]

end Feit.RationalMatrixBlockScalarExtensionR23
