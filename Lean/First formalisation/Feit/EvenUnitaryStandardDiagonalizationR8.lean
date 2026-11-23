import Feit.EvenUnitaryCyclicEigenvaluesR8

/-! The original standard even-unitary torus embedding has a constructed
cyclic diagonalizer and its literal unitary Frobenius cocycle. The same
quadratic embedding and original hyperbolic isometry occur throughout. -/

noncomputable section
open scoped Classical
namespace Feit.EvenUnitaryStandardDiagonalizationR8
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open EvenUnitaryStandardCoordinatesR8 FiniteFieldFixedMatricesR3
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (s : ℕ) (hs : 0 < s)

def conjugator : GeneralLinearGroup (Fin (2*s)) L :=
  permutationUnit L (shift s) * standardReindex L s
    (EvenUnitaryHyperbolicDiagonalizationR8.conjugator F K L hquad e s hs)

theorem conjugator_frobenius :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (conjugator F K L hquad e s hs)) =
      (permutationUnit L (finRotate (2*s)))⁻¹ * conjugator F K L hquad e s hs := by
  have hp : permutationUnit L (shift s) * (standardReindex L s
      (permutationUnit L (EvenUnitaryBlockCoordinatesR8.rotation s)))⁻¹ *
        (permutationUnit L (shift s))⁻¹ = (permutationUnit L (finRotate (2*s)))⁻¹ := by
    rw [← map_inv, change_coordinates, map_inv, rotation_reindex L s hs]
  unfold conjugator
  rw [map_mul, map_mul, PermutationMatrixAutomorphismsR7.coefficients_permutation,
    PermutationMatrixAutomorphismsR7.inverseTranspose_permutation, standardReindex_graph,
    EvenUnitaryHyperbolicDiagonalizationR8.conjugator_frobenius, map_mul, map_inv]
  calc
    _ = (permutationUnit L (shift s) * (standardReindex L s
        (permutationUnit L (EvenUnitaryBlockCoordinatesR8.rotation s)))⁻¹ *
          (permutationUnit L (shift s))⁻¹) *
        (permutationUnit L (shift s) * standardReindex L s
          (EvenUnitaryHyperbolicDiagonalizationR8.conjugator F K L hquad e s hs)) := by group
    _ = _ := by rw [hp]

theorem embedding_conjugation (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    conjugator F K L hquad e s hs *
      unitEmbedding e.toRingHom (FiniteUnitaryEvenCycleR6.embedding F K L hquad e s hs x).val *
        (conjugator F K L hquad e s hs)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin (2*s))
        (fun j => (inverseFrobenius F L)^[j.val] x.val) := by
  change conjugator F K L hquad e s hs * unitEmbedding e.toRingHom
    (UnitaryPairedRegularEmbeddingR6.pairedHom F K hquad s
      (FiniteUnitaryEvenCycleR6.regular F K L hquad e s hs x)).val *
    (conjugator F K L hquad e s hs)⁻¹ = _
  rw [embedded_pairedHom]
  unfold conjugator
  calc
    _ = permutationUnit L (shift s) * standardReindex L s
        (EvenUnitaryHyperbolicDiagonalizationR8.conjugator F K L hquad e s hs *
          unitEmbedding e.toRingHom
            ((MarkedUnitaryHyperbolicFormR6.isometry F K hquad s 0)⁻¹ *
              (MarkedUnitaryLeviFactorsR6.inverseHom F K hquad s 0
                (FiniteUnitaryEvenCycleR6.regular F K L hquad e s hs x, 1)).val *
                  MarkedUnitaryHyperbolicFormR6.isometry F K hquad s 0) *
          (EvenUnitaryHyperbolicDiagonalizationR8.conjugator F K L hquad e s hs)⁻¹) *
        (permutationUnit L (shift s))⁻¹ := by
      simp only [map_mul, map_inv]
      group
    _ = _ := by
      rw [EvenUnitaryHyperbolicDiagonalizationR8.conjugator_diagonal, change_coordinates,
        EvenUnitaryCyclicEigenvaluesR8.cyclic_diagonal]

def primalConjugator : GeneralLinearGroup (Fin (2*s)) L :=
  (conjugator F K L hquad e s hs)⁻¹

theorem primal_frobenius :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (primalConjugator F K L hquad e s hs)) =
      primalConjugator F K L hquad e s hs * permutationUnit L (finRotate (2*s)) := by
  unfold primalConjugator
  rw [map_inv, map_inv, conjugator_frobenius, _root_.mul_inv_rev, inv_inv]

theorem embedding_diagonal (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    unitEmbedding e.toRingHom (FiniteUnitaryEvenCycleR6.embedding F K L hquad e s hs x).val =
      primalConjugator F K L hquad e s hs *
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin (2*s))
          (fun j => (inverseFrobenius F L)^[j.val] x.val) *
        (primalConjugator F K L hquad e s hs)⁻¹ := by
  rw [primalConjugator, inv_inv, ← embedding_conjugation F K L hquad e s hs x]
  group

end Feit.EvenUnitaryStandardDiagonalizationR8
