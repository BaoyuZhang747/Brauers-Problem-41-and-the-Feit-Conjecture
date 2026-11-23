import Feit.FiniteFieldMatrixCarrier
import Feit.ProjectiveDiagonalCentralizerR6
import Mathlib.RingTheory.Discriminant

/-! Simultaneous diagonalization of the actual regular representation by
its explicit evaluation matrix. Its invertibility follows from separability
and the discriminant of the given basis. No conjugating matrix or spectral
comparison is supplied. The concrete Frobenius enumeration is separate. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.SeparableRegularDiagonalizationR7
open Matrix

variable (F K L I : Type*) [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Module.Finite F K]
  [Algebra.IsSeparable F K] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (b : Module.Basis I F K) (e : I ≃ (K →ₐ[F] L))

def evaluationMatrix : Matrix I I L := fun i j => e i (b j)

theorem evaluationMatrix_transpose : evaluationMatrix F K L I b e =
    (Algebra.embeddingsMatrixReindex F L (b : I → K) e).transpose := by
  ext i j
  rfl

theorem evaluationMatrix_det_ne_zero : (evaluationMatrix F K L I b e).det ≠ 0 := by
  rw [evaluationMatrix_transpose, Matrix.det_transpose]
  intro he
  have hd := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F L (b : I → K) e
  rw [he, zero_pow (by decide : 2 ≠ 0)] at hd
  exact Algebra.discr_not_zero_of_basis F b ((algebraMap F L).injective (hd.trans (map_zero _).symm))

def conjugator : GeneralLinearGroup I L :=
  GeneralLinearGroup.mk'' (evaluationMatrix F K L I b e)
    (isUnit_iff_ne_zero.mpr (evaluationMatrix_det_ne_zero F K L I b e))

theorem conjugator_value : (conjugator F K L I b e).val = evaluationMatrix F K L I b e := rfl

theorem evaluationMatrix_mul (x : K) :
    evaluationMatrix F K L I b e * (Algebra.leftMulMatrix b x).map (algebraMap F L) =
      Matrix.diagonal (fun i => e i x) * evaluationMatrix F K L I b e := by
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.map_apply, evaluationMatrix,
    Algebra.leftMulMatrix_eq_repr_mul]
  have hx := congrArg (e i) (b.sum_repr (x * b j))
  simpa only [map_sum, map_smul, Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm] using hx

theorem regular_intertwine (x : Kˣ) :
    conjugator F K L I b e *
      Units.map (algebraMap F L).mapMatrix.toMonoidHom (FiniteFieldMatrixCarrier.regular b x) =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L I
        (fun i => Units.map (e i).toMonoidHom x) * conjugator F K L I b e := by
  apply Units.ext
  exact evaluationMatrix_mul F K L I b e x.val

theorem regular_conjugation (x : Kˣ) :
    conjugator F K L I b e *
      Units.map (algebraMap F L).mapMatrix.toMonoidHom (FiniteFieldMatrixCarrier.regular b x) *
        (conjugator F K L I b e)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L I
        (fun i => Units.map (e i).toMonoidHom x) := by
  rw [regular_intertwine, mul_assoc, mul_inv_cancel, mul_one]

end Feit.SeparableRegularDiagonalizationR7
