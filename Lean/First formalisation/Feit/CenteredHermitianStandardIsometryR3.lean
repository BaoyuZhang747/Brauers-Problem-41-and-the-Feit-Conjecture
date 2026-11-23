import Feit.QuadraticHermitianBlockAssemblyR3
import Feit.CenteredReversalBlocksR3
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! An actual isometry from the signed reversing Hermitian form on any
finite family of strings to the identity form. Reversal pairs use the
explicit trace-one hyperbolic construction; fixed middle coordinates use
the actual finite-field norm lift. No classification input is used. -/

noncomputable section
namespace Feit.CenteredHermitianStandardIsometryR3
open CenteredJordanSumR2 CenteredStringHermitianR2 CenteredReversalBlocksR3
open QuadraticFiniteFieldTraceOneR2 QuadraticHermitianPairIsometryR3
open QuadraticHermitianBlockAssemblyR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

omit [Fintype S] [DecidableEq S] in
theorem fixed_coefficient (i : Fixed lengths) :
    sigma F K hquad (coefficients F K hquad lengths i.val) =
      coefficients F K hquad lengths i.val := by
  rw [coefficients_sigma, ← i.property]

def localForm (b : Blocks lengths) : Matrix (Fin (blockSize lengths b))
    (Fin (blockSize lengths b)) K :=
  match b with
  | .inl i => pairForm F K hquad (coefficients F K hquad lengths i.val)
  | .inr i => lineForm K (coefficients F K hquad lengths i.val)

def localIsometry (b : Blocks lengths) :
    (Matrix (Fin (blockSize lengths b)) (Fin (blockSize lengths b)) K)ˣ :=
  match b with
  | .inl i => pairIsometry F K hquad (coefficients F K hquad lengths i.val)
      (coefficients_ne_zero F K hquad lengths i.val)
  | .inr i => lineIsometry F K hquad (coefficients F K hquad lengths i.val)
      (coefficients_ne_zero F K hquad lengths i.val) (fixed_coefficient F K hquad lengths i)

theorem localIsometry_gram (b : Blocks lengths) :
    (((localIsometry F K hquad lengths b).val).map (sigma F K hquad)).transpose *
      localForm F K hquad lengths b * (localIsometry F K hquad lengths b).val = 1 := by
  cases b with
  | inl i => exact pairIsometry_gram F K hquad _ (coefficients_ne_zero F K hquad lengths i.val)
  | inr i =>
    exact lineIsometry_gram F K hquad _ (coefficients_ne_zero F K hquad lengths i.val)
      (fixed_coefficient F K hquad lengths i)

theorem hermitianForm_orbits :
    (hermitianForm F K hquad lengths).submatrix (orbitEquiv lengths) (orbitEquiv lengths) =
      Matrix.blockDiagonal' (localForm F K hquad lengths) := by
  classical
  ext ⟨b, i⟩ ⟨c, j⟩
  by_cases hbc : b = c
  · subst c
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_eq,
      hermitianForm_apply, reversal_eq_iff_same_block_coordinate]
    cases b with
    | inl p =>
      fin_cases i <;> fin_cases j <;>
        simp [localForm, pairForm, blockReversal, Fin.rev, ← coefficients_sigma]
    | inr f =>
      fin_cases i
      fin_cases j
      simp [localForm, lineForm, blockReversal]
  · rw [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hbc,
      hermitianForm_apply, if_neg (reversal_ne_of_block_ne lengths b c hbc i j)]

def blockIsometry :
    (Matrix (Σ b : Blocks lengths, Fin (blockSize lengths b))
      (Σ b : Blocks lengths, Fin (blockSize lengths b)) K)ˣ := by
  classical
  exact blockDiagonalUnit K (fun b : Blocks lengths => Fin (blockSize lengths b))
    (localIsometry F K hquad lengths)

theorem blockIsometry_gram :
    (((blockIsometry F K hquad lengths).val).map (sigma F K hquad)).transpose *
      (hermitianForm F K hquad lengths).submatrix (orbitEquiv lengths) (orbitEquiv lengths) *
        (blockIsometry F K hquad lengths).val = 1 := by
  classical
  rw [hermitianForm_orbits]
  change (((blockDiagonalUnit K _ (localIsometry F K hquad lengths)).val).map _).transpose *
    Matrix.blockDiagonal' (localForm F K hquad lengths) *
      (blockDiagonalUnit K _ (localIsometry F K hquad lengths)).val = _
  rw [blockDiagonalUnit_gram]
  simp only [localIsometry_gram]
  exact Matrix.blockDiagonal'_one

/-- The constructed isometry in the original, unaltered source coordinates. -/
def sourceIsometry : (Matrix (Index lengths) (Index lengths) K)ˣ := by
  classical
  exact Units.mapEquiv (Matrix.reindexRingEquiv K (orbitEquiv lengths)).toMulEquiv
    (blockIsometry F K hquad lengths)

theorem sourceIsometry_val :
    (sourceIsometry F K hquad lengths).val =
      Matrix.reindexRingEquiv K (orbitEquiv lengths) (blockIsometry F K hquad lengths).val := rfl

theorem sourceIsometry_gram :
    (((sourceIsometry F K hquad lengths).val).map (sigma F K hquad)).transpose *
      hermitianForm F K hquad lengths * (sourceIsometry F K hquad lengths).val = 1 := by
  classical
  let R := Matrix.reindexRingEquiv K (orbitEquiv lengths)
  have hmap (X : Matrix (Σ b : Blocks lengths, Fin (blockSize lengths b))
      (Σ b : Blocks lengths, Fin (blockSize lengths b)) K) :
      ((R X).map (sigma F K hquad)).transpose = R ((X.map (sigma F K hquad)).transpose) := by
    ext i j
    rfl
  have hH : R ((hermitianForm F K hquad lengths).submatrix
      (orbitEquiv lengths) (orbitEquiv lengths)) = hermitianForm F K hquad lengths :=
    R.apply_symm_apply (hermitianForm F K hquad lengths)
  rw [sourceIsometry_val]
  change ((R (blockIsometry F K hquad lengths).val).map _).transpose *
    hermitianForm F K hquad lengths * R (blockIsometry F K hquad lengths).val = _
  rw [hmap, ← hH, ← map_mul, ← map_mul, blockIsometry_gram, map_one]

end Feit.CenteredHermitianStandardIsometryR3
