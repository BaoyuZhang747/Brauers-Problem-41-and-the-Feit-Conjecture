import Feit.EvenUnitaryInterleavingR8
import Feit.FiniteUnitaryEvenCycleR6
import Feit.PermutationMatrixAutomorphismsR7
import Feit.SourceStandardFrobeniusIndexR7

/-! Exact coordinate transport between the original even-cycle standard GU
embedding and the cyclic even/odd eigenbasis. The original standard-index
equivalence is retained; its difference from the cyclic ordering is an
explicit permutation matrix. -/

noncomputable section
open scoped Classical
namespace Feit.EvenUnitaryStandardCoordinatesR8
open Matrix MarkedLinearParabolicGeometryR6 MatrixPermutationConjugationR3
open MarkedUnitaryHyperbolicFormR6 MatrixGraphFrobeniusR3
open FiniteFieldFixedMatricesR3

def shift (s : ℕ) : Equiv.Perm (Fin (2*s)) :=
  (standardIndexEquiv s 0).symm.trans (EvenUnitaryInterleavingR8.indexEquiv s)

variable (L : Type*) [Field L] (s : ℕ)

def standardReindex : GeneralLinearGroup (Index s 0) L ≃* GeneralLinearGroup (Fin (2*s)) L :=
  Units.mapEquiv (Matrix.reindexRingEquiv L (standardIndexEquiv s 0)).toMulEquiv

def cycleReindex : GeneralLinearGroup (Index s 0) L ≃* GeneralLinearGroup (Fin (2*s)) L :=
  Units.mapEquiv (Matrix.reindexRingEquiv L (EvenUnitaryInterleavingR8.indexEquiv s)).toMulEquiv

theorem change_coordinates (g : GeneralLinearGroup (Index s 0) L) :
    permutationUnit L (shift s) * standardReindex L s g * (permutationUnit L (shift s))⁻¹ =
      cycleReindex L s g := by
  rw [← reindex_units_eq_conjugation]
  apply Units.ext
  ext i j
  change g.val ((standardIndexEquiv s 0).symm ((shift s).symm i))
      ((standardIndexEquiv s 0).symm ((shift s).symm j)) =
    g.val ((EvenUnitaryInterleavingR8.indexEquiv s).symm i)
      ((EvenUnitaryInterleavingR8.indexEquiv s).symm j)
  simp only [shift, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

theorem rotation_reindex (hs : 0 < s) :
    cycleReindex L s (permutationUnit L (EvenUnitaryBlockCoordinatesR8.rotation s)) =
      permutationUnit L (finRotate (2*s)) := by
  rw [cycleReindex, SourceStandardFrobeniusIndexR7.reindex_permutationUnit]
  congr 1
  ext i
  obtain ⟨j, rfl⟩ := (EvenUnitaryInterleavingR8.indexEquiv s).surjective i
  rw [SourceStandardFrobeniusIndexR7.transfer_index]
  exact congrArg Fin.val (EvenUnitaryInterleavingR8.rotation_index s hs j)

theorem standardReindex_graph (σ : L ≃+* L) (g : GeneralLinearGroup (Index s 0) L) :
    inverseTranspose (coefficients σ (standardReindex L s g)) =
      standardReindex L s (inverseTranspose (coefficients σ g)) := by
  rw [standardReindex, PermutationMatrixAutomorphismsR7.reindex_coefficients,
    PermutationMatrixAutomorphismsR7.reindex_inverseTranspose]

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)

theorem embedded_pairedHom (A : GeneralLinearGroup (Fin s) K) :
    unitEmbedding e.toRingHom (UnitaryPairedRegularEmbeddingR6.pairedHom F K hquad s A).val =
      standardReindex L s (unitEmbedding e.toRingHom
        ((isometry F K hquad s 0)⁻¹ *
          (MarkedUnitaryLeviFactorsR6.inverseHom F K hquad s 0 (A,1)).val * isometry F K hquad s 0)) := by
  apply Units.ext
  rfl

end Feit.EvenUnitaryStandardCoordinatesR8
