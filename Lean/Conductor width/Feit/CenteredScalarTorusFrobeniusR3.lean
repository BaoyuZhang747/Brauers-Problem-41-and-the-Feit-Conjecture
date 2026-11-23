import Feit.MatrixGraphFrobeniusR3
import Feit.CenteredScalarCoefficientMapR3

/-! The actual ambient coefficient/graph Frobenius on the block-scalar
centralizer. The unitary form is the literal weighted reversing matrix,
with arbitrary nonzero coefficients. Thus the coordinate Frobenius and
inverse-Frobenius used for root-based Lang solutions are not assumed to
agree with the ambient automorphism: their agreement is proved here. -/

noncomputable section
namespace Feit.CenteredScalarTorusFrobeniusR3
open CenteredJordanSumR2 CenteredStringHermitianR2 WeightedReversalHermitianR2
open CenteredBlockScalarCentralizerR3 CenteredInvertibleCentralizerR3
open MatrixGraphFrobeniusR3
open CenteredScalarCoefficientMapR3
variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]
variable (lengths : S → ℕ)

def formUnit (c : Index lengths → K) (hc : ∀ i, c i ≠ 0) :
    (Matrix (Index lengths) (Index lengths) K)ˣ where
  val := formMatrix (reversal lengths) c
  inv := inverseFormMatrix (reversal lengths) c
  val_inv := form_mul_inverse _ _ (reversal_involutive lengths) hc
  inv_val := inverse_mul_form _ _ (reversal_involutive lengths) hc

theorem formMatrix_commutes (c : Index lengths → K) (d : S → K) :
    formMatrix (reversal lengths) c * blockScalar lengths d =
      blockScalar lengths d * formMatrix (reversal lengths) c := by
  rw [blockScalar_eq_diagonal]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, formMatrix,
    Matrix.diagonal_mul, reversalMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : reversal lengths i = j
  · subst j
    simp only [ite_true, mul_one]
    change c i * d i.1 = d i.1 * c i
    exact mul_comm _ _
  · simp [h]

theorem formUnit_commutes (c : Index lengths → K) (hc : ∀ i, c i ≠ 0)
    (d : S → Kˣ) :
    formUnit lengths c hc * scalarUnitHom lengths d =
      scalarUnitHom lengths d * formUnit lengths c hc := by
  apply Units.ext
  exact formMatrix_commutes lengths c (fun s => (d s : K))

theorem inverseTranspose_scalar (d : S → Kˣ) :
    inverseTranspose (scalarUnitHom lengths d) = scalarUnitHom lengths (d⁻¹) := by
  apply Units.ext
  change (blockScalar lengths (fun s => (((d s)⁻¹ : Kˣ) : K))).transpose =
    blockScalar lengths (fun s => (((d s)⁻¹ : Kˣ) : K))
  simp [blockScalar_eq_diagonal]

theorem twisted_scalar (σ : K ≃+* K) (c : Index lengths → K)
    (hc : ∀ i, c i ≠ 0) (d : S → Kˣ) :
    twisted σ (formUnit lengths c hc) (scalarUnitHom lengths d) =
      scalarUnitHom lengths (fun s => (Units.mapEquiv σ.toMulEquiv (d s))⁻¹) := by
  rw [twisted_apply, coefficients_scalarUnitHom, inverseTranspose_scalar]
  have h := formUnit_commutes lengths c hc
    (fun s => (Units.mapEquiv σ.toMulEquiv (d s))⁻¹)
  change (formUnit lengths c hc)⁻¹ *
    scalarUnitHom lengths (fun s => (Units.mapEquiv σ.toMulEquiv (d s))⁻¹) *
    formUnit lengths c hc = _
  rw [mul_assoc, ← h, inv_mul_cancel_left]

end Feit.CenteredScalarTorusFrobeniusR3
