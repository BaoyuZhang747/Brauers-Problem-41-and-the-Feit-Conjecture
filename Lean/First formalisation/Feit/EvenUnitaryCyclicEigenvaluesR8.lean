import Feit.EvenUnitaryHyperbolicDiagonalizationR8
import Feit.EvenUnitaryStandardCoordinatesR8

/-! The actual paired regular eigenvalues, in their literal even/odd
interleaving, are the original inverse-Frobenius cycle. No spectral or
cycle-order comparison is supplied as a hypothesis. -/

noncomputable section
open scoped Classical
namespace Feit.EvenUnitaryCyclicEigenvaluesR8
open Matrix MatrixGraphFrobeniusR3 ProjectiveDiagonalCentralizerR6
open MarkedLinearParabolicGeometryR6 MarkedLinearLeviFactorsR6
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFieldFixedMatricesR3 EvenUnitaryStandardCoordinatesR8

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L) (s : ℕ)

theorem square_iterate (j : ℕ) (x : Lˣ) :
    (QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[j] x =
      (inverseFrobenius F L)^[2*j] x := by
  rw [← QuadraticScalarFrobeniusR6.square_eq F K L hquad e]
  calc
    _ = (((inverseFrobenius F L)^2)^j) x := (aut_pow_apply _ j x).symm
    _ = ((inverseFrobenius F L)^(2*j)) x :=
      congrArg (fun a : MulAut Lˣ => a x) (pow_mul (inverseFrobenius F L) 2 j).symm
    _ = _ := aut_pow_apply _ _ _

theorem graph_diagonal (u : Fin s → Lˣ) :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (diagonalUnit L (Fin s) u)) =
      diagonalUnit L (Fin s) (fun j => inverseFrobenius F L (u j)) := by
  apply Units.ext
  ext i j
  change qFrobeniusEquiv F L (Matrix.diagonal (fun j => ((u j)⁻¹ : Lˣ).val) j i) =
    Matrix.diagonal (fun j => (inverseFrobenius F L (u j)).val) i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq, qFrobeniusEquiv_apply,
      inverseFrobenius_val, Units.val_inv_eq_inv_val, inv_pow]
  · simp only [Matrix.diagonal_apply, if_neg hij, if_neg (Ne.symm hij), map_zero]

def blockTuple (x : Lˣ) : Index s 0 → Lˣ
  | .inl j => (QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[j.val] x
  | .inr (.inl j) => Fin.elim0 j
  | .inr (.inr j) => inverseFrobenius F L
      ((QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[j.val] x)

theorem blockTuple_index (x : Lˣ) (i : Index s 0) :
    blockTuple F K L hquad e s x i =
      (inverseFrobenius F L)^[((EvenUnitaryInterleavingR8.indexEquiv s) i).val] x := by
  rcases i with i | (i | i)
  · change (QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[i.val] x = _
    rw [EvenUnitaryInterleavingR8.index_first, square_iterate]
  · exact Fin.elim0 i
  · change inverseFrobenius F L
      ((QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[i.val] x) = _
    rw [EvenUnitaryInterleavingR8.index_last, square_iterate,
      Function.iterate_succ_apply']

theorem eigenvalues_diagonal (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    assembleUnit L s 0 (EvenUnitaryHyperbolicDiagonalizationR8.eigenvalues F K L hquad e s x) =
      diagonalUnit L (Index s 0) (blockTuple F K L hquad e s x.val) := by
  change assembleUnit L s 0 (diagonalUnit L (Fin s) _, 1,
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (diagonalUnit L (Fin s) _))) = _
  rw [graph_diagonal]
  apply Units.ext
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | simp [assembleUnit, assemble, diagonalUnit, Matrix.diagonal_apply, blockTuple]

theorem cyclic_diagonal (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    cycleReindex L s (assembleUnit L s 0
      (EvenUnitaryHyperbolicDiagonalizationR8.eigenvalues F K L hquad e s x)) =
        diagonalUnit L (Fin (2*s)) (fun j => (inverseFrobenius F L)^[j.val] x.val) := by
  rw [eigenvalues_diagonal]
  apply Units.ext
  change Matrix.reindex _ _ (Matrix.diagonal _) = Matrix.diagonal _
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
    have hh := blockTuple_index F K L hquad e s x.val
      ((EvenUnitaryInterleavingR8.indexEquiv s).symm i)
    rw [Equiv.apply_symm_apply] at hh
    exact congrArg Units.val hh
  · have he := (EvenUnitaryInterleavingR8.indexEquiv s).symm.injective.ne hij
    simp [Matrix.reindex_apply, Matrix.diagonal_apply, hij, he]

end Feit.EvenUnitaryCyclicEigenvaluesR8
