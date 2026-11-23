import Feit.GeometricSourceUnitaryFactorDiagonalizationR8
import Feit.GeometricSourceUnitaryTorusR6
import Feit.GeometricSourceProfileCycleCoordinatesR7

/-! The original finite GU profile torus is conjugated to its literal
Frobenius-cycle diagonal tuple. The conjugator is the block sum of the
constructed odd/even cycle evaluation matrices, followed by the original source
index equivalence. No torus conjugacy or character comparison is assumed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceUnitaryDiagonalizationR8
open Matrix GeometricSourceTorusTermsR6 FiniteTorusCharacterFourierR3
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open GeometricSourceProfileCycleCoordinatesR7 FiniteUnitaryEigenKernelProfilesR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (n : ℕ) (mu : UnitaryLabels F L n)

def blockReindex :
    (∀ c : Cycle (inverseFrobenius F L) (commonLevel n) n mu,
      GeneralLinearGroup (Fin (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c)) L) →*
      GeneralLinearGroup (Fin n) L :=
  (Units.mapEquiv (Matrix.reindexRingEquiv L
    (GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu)).toMulEquiv).toMonoidHom.comp
    (DependentBlockDiagonalDetR6.blockHom (fun c : Cycle (inverseFrobenius F L) (commonLevel n) n mu =>
      Fin (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c)) L)

def conjugator : GeneralLinearGroup (Fin n) L :=
  blockReindex F L n mu (fun c => GeometricSourceUnitaryFactorDiagonalizationR8.conjugator F K L hquad e hGrove _
    (cycleDegree_pos (inverseFrobenius F L) (commonLevel n) n mu c))

theorem embedded_blocks (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val =
      blockReindex F L n mu (fun c => FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
        (GeometricSourceUnitaryTorusR6.factors F K L hquad e hGrove n mu c (x c)).val) := by
  apply Units.ext
  change (Matrix.reindex _ _ (Matrix.blockDiagonal'
    (fun c => (GeometricSourceUnitaryTorusR6.factors F K L hquad e hGrove n mu c (x c)).val.val))).map e.toRingHom =
      Matrix.reindex _ _ (Matrix.blockDiagonal'
        (fun c => (GeometricSourceUnitaryTorusR6.factors F K L hquad e hGrove n mu c (x c)).val.val.map e.toRingHom))
  ext i j
  simpa only [Matrix.reindex_apply, Matrix.map_apply, Matrix.submatrix_apply,
    StandardUnitaryBlockEmbeddingR6.indexEquiv, GeometricSourceCycleMatrixR6.indexEquiv] using congrArg (fun M => M
    ((GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu).symm i)
    ((GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu).symm j))
    (Matrix.blockDiagonal'_map
      (fun c => (GeometricSourceUnitaryTorusR6.factors F K L hquad e hGrove n mu c (x c)).val.val)
      e.toRingHom (map_zero _))

theorem diagonal_blocks (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    blockReindex F L n mu (fun c => ProjectiveDiagonalCentralizerR6.diagonalUnit L _
      (fun j => (inverseFrobenius F L)^[j.val] (x c).val)) =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L _
        (primalTuple (inverseFrobenius F L) (commonLevel n) n mu x) := by
  apply Units.ext
  change Matrix.reindex _ _ (Matrix.blockDiagonal'
    (fun c : Cycle (inverseFrobenius F L) (commonLevel n) n mu =>
      Matrix.diagonal (fun j : Fin (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c) =>
        (((inverseFrobenius F L)^[j.val] (x c).val) : L)))) =
      Matrix.diagonal (fun i => ((primalTuple (inverseFrobenius F L) (commonLevel n) n mu x i : Lˣ) : L))
  rw [Matrix.blockDiagonal'_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.reindex_apply, primalTuple]
  · have he := (GeometricSourceCycleMatrixR6.indexEquiv
      (inverseFrobenius F L) (commonLevel n) n mu).symm.injective.ne hij
    simp [Matrix.reindex_apply, Matrix.diagonal_apply, hij, he]

theorem embedding_conjugation (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    conjugator F K L hquad e hGrove n mu * FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val * (conjugator F K L hquad e hGrove n mu)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L _
        (primalTuple (inverseFrobenius F L) (commonLevel n) n mu x) := by
  rw [embedded_blocks]
  unfold conjugator
  rw [← map_inv, ← map_mul, ← map_mul]
  have hh : (fun c => GeometricSourceUnitaryFactorDiagonalizationR8.conjugator F K L hquad e hGrove _
      (cycleDegree_pos (inverseFrobenius F L) (commonLevel n) n mu c)) *
      (fun c => FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
        (GeometricSourceUnitaryTorusR6.factors F K L hquad e hGrove n mu c (x c)).val) *
      (fun c => GeometricSourceUnitaryFactorDiagonalizationR8.conjugator F K L hquad e hGrove _
        (cycleDegree_pos (inverseFrobenius F L) (commonLevel n) n mu c))⁻¹ =
      (fun c => ProjectiveDiagonalCentralizerR6.diagonalUnit L _
        (fun j => (inverseFrobenius F L)^[j.val] (x c).val)) := by
    funext c
    exact GeometricSourceUnitaryFactorDiagonalizationR8.embedding_conjugation F K L hquad e hGrove _ _ (x c)
  rw [hh]
  exact diagonal_blocks F L n mu x

def primalConjugator : GeneralLinearGroup (Fin n) L := (conjugator F K L hquad e hGrove n mu)⁻¹

theorem embedding_diagonal (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val =
      primalConjugator F K L hquad e hGrove n mu * ProjectiveDiagonalCentralizerR6.diagonalUnit L _
        (primalTuple (inverseFrobenius F L) (commonLevel n) n mu x) * (primalConjugator F K L hquad e hGrove n mu)⁻¹ := by
  have hh := embedding_conjugation F K L hquad e hGrove n mu x
  unfold primalConjugator
  rw [inv_inv, ← hh]
  group

end Feit.GeometricSourceUnitaryDiagonalizationR8
