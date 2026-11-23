import Feit.FiniteFrobeniusRegularDiagonalizationR7
import Feit.GeometricSourceLinearTorusR6
import Feit.GeometricSourceProfileCycleCoordinatesR7

/-! The original finite GL profile torus is conjugated to its literal
Frobenius-cycle diagonal tuple. The conjugator is the block sum of the
constructed regular evaluation matrices, followed by the original source
index equivalence. No torus conjugacy or character comparison is assumed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceLinearDiagonalizationR7
open Matrix GeometricSourceTorusTermsR6 FiniteTorusCharacterFourierR3
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open GeometricSourceProfileCycleCoordinatesR7

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (mu : LinearLabels F L n)

def blockReindex :
    (∀ c : Cycle (scalarFrobenius F L) (commonLevel n) n mu,
      GeneralLinearGroup (Fin (cycleDegree (scalarFrobenius F L) (commonLevel n) n mu c)) L) →*
      GeneralLinearGroup (Fin n) L :=
  (Units.mapEquiv (Matrix.reindexRingEquiv L
    (GeometricSourceCycleMatrixR6.indexEquiv (scalarFrobenius F L) (commonLevel n) n mu)).toMulEquiv).toMonoidHom.comp
    (DependentBlockDiagonalDetR6.blockHom (fun c : Cycle (scalarFrobenius F L) (commonLevel n) n mu =>
      Fin (cycleDegree (scalarFrobenius F L) (commonLevel n) n mu c)) L)

def conjugator : GeneralLinearGroup (Fin n) L :=
  blockReindex F L n mu (fun c => FiniteFrobeniusRegularDiagonalizationR7.conjugator F L _
    (cycleDegree_pos (scalarFrobenius F L) (commonLevel n) n mu c))

theorem embedded_blocks (x : Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
      (GeometricSourceLinearTorusR6.embedding F L n mu x) =
      blockReindex F L n mu (fun c => FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
        (GeometricSourceLinearTorusR6.factors F L n mu c (x c))) := by
  apply Units.ext
  change (Matrix.reindex _ _ (Matrix.blockDiagonal'
    (fun c => (GeometricSourceLinearTorusR6.factors F L n mu c (x c)).val))).map (algebraMap F L) =
      Matrix.reindex _ _ (Matrix.blockDiagonal'
        (fun c => (GeometricSourceLinearTorusR6.factors F L n mu c (x c)).val.map (algebraMap F L)))
  ext i j
  simpa only [Matrix.reindex_apply, Matrix.map_apply, Matrix.submatrix_apply] using congrArg (fun M => M
    ((GeometricSourceCycleMatrixR6.indexEquiv (scalarFrobenius F L) (commonLevel n) n mu).symm i)
    ((GeometricSourceCycleMatrixR6.indexEquiv (scalarFrobenius F L) (commonLevel n) n mu).symm j))
    (Matrix.blockDiagonal'_map
      (fun c => (GeometricSourceLinearTorusR6.factors F L n mu c (x c)).val)
      (algebraMap F L) (map_zero _))

theorem diagonal_blocks (x : Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    blockReindex F L n mu (fun c => ProjectiveDiagonalCentralizerR6.diagonalUnit L _
      (fun j => (scalarFrobenius F L)^[j.val] (x c).val)) =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L _
        (primalTuple (scalarFrobenius F L) (commonLevel n) n mu x) := by
  apply Units.ext
  change Matrix.reindex _ _ (Matrix.blockDiagonal'
    (fun c : Cycle (scalarFrobenius F L) (commonLevel n) n mu =>
      Matrix.diagonal (fun j : Fin (cycleDegree (scalarFrobenius F L) (commonLevel n) n mu c) =>
        (((scalarFrobenius F L)^[j.val] (x c).val) : L)))) =
      Matrix.diagonal (fun i => ((primalTuple (scalarFrobenius F L) (commonLevel n) n mu x i : Lˣ) : L))
  rw [Matrix.blockDiagonal'_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.reindex_apply, primalTuple]
  · have he := (GeometricSourceCycleMatrixR6.indexEquiv
      (scalarFrobenius F L) (commonLevel n) n mu).symm.injective.ne hij
    simp [Matrix.reindex_apply, Matrix.diagonal_apply, hij, he]

theorem embedding_conjugation (x : Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    conjugator F L n mu * FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
      (GeometricSourceLinearTorusR6.embedding F L n mu x) * (conjugator F L n mu)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L _
        (primalTuple (scalarFrobenius F L) (commonLevel n) n mu x) := by
  rw [embedded_blocks]
  unfold conjugator
  rw [← map_inv, ← map_mul, ← map_mul]
  have hh : (fun c => FiniteFrobeniusRegularDiagonalizationR7.conjugator F L _
      (cycleDegree_pos (scalarFrobenius F L) (commonLevel n) n mu c)) *
      (fun c => FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
        (GeometricSourceLinearTorusR6.factors F L n mu c (x c))) *
      (fun c => FiniteFrobeniusRegularDiagonalizationR7.conjugator F L _
        (cycleDegree_pos (scalarFrobenius F L) (commonLevel n) n mu c))⁻¹ =
      (fun c => ProjectiveDiagonalCentralizerR6.diagonalUnit L _
        (fun j => (scalarFrobenius F L)^[j.val] (x c).val)) := by
    funext c
    exact FiniteFrobeniusRegularDiagonalizationR7.embedding_conjugation F L _ _ (x c)
  rw [hh]
  exact diagonal_blocks F L n mu x

def primalConjugator : GeneralLinearGroup (Fin n) L := (conjugator F L n mu)⁻¹

theorem embedding_diagonal (x : Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
      (GeometricSourceLinearTorusR6.embedding F L n mu x) =
      primalConjugator F L n mu * ProjectiveDiagonalCentralizerR6.diagonalUnit L _
        (primalTuple (scalarFrobenius F L) (commonLevel n) n mu x) * (primalConjugator F L n mu)⁻¹ := by
  have hh := embedding_conjugation F L n mu x
  unfold primalConjugator
  rw [inv_inv, ← hh]
  group

end Feit.GeometricSourceLinearDiagonalizationR7
