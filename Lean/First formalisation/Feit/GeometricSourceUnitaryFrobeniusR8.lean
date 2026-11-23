import Feit.GeometricSourceUnitaryDiagonalizationR8
import Feit.PermutationMatrixAutomorphismsR7

/-! Exact Frobenius cocycle of the constructed original GU profile
conjugator. The permutation is the literal rotation of the original cycle
blocks, transported by the original rank index equivalence. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceUnitaryFrobeniusR8
open Matrix GeometricSourceTorusTermsR6 FiniteTorusCharacterFourierR3
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open GeometricSourceProfileCycleCoordinatesR7 GeometricSourceUnitaryDiagonalizationR8
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (mu : UnitaryLabels F L n)

theorem blockReindex_entry
    (g : ∀ c : Cycle (inverseFrobenius F L) (commonLevel n) n mu,
      GeneralLinearGroup (Fin (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c)) L)
    (i j : Index (inverseFrobenius F L) (commonLevel n) n mu) :
    (blockReindex F L n mu g).val
      (GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu i)
      (GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu j) =
        Matrix.blockDiagonal' (fun c => (g c).val) i j := by
  simp [blockReindex, Matrix.reindexRingEquiv, Matrix.reindex_apply,
    DependentBlockDiagonalDetR6.blockHom_val]

theorem coefficients_blocks (sigma : L ≃+* L)
    (g : ∀ c : Cycle (inverseFrobenius F L) (commonLevel n) n mu,
      GeneralLinearGroup (Fin (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c)) L) :
    coefficients sigma (blockReindex F L n mu g) =
      blockReindex F L n mu (fun c => coefficients sigma (g c)) := by
  apply Units.ext
  change (Matrix.reindex _ _ (Matrix.blockDiagonal' (fun c => (g c).val))).map sigma =
    Matrix.reindex _ _ (Matrix.blockDiagonal' (fun c => (g c).val.map sigma))
  ext i j
  simpa only [Matrix.reindex_apply, Matrix.map_apply, Matrix.submatrix_apply] using congrArg (fun M => M
    ((GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu).symm i)
    ((GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu).symm j))
    (Matrix.blockDiagonal'_map (fun c => (g c).val) sigma (map_zero _))

theorem permutation_blocks :
    blockReindex F L n mu (fun c => permutationUnit L
      (finRotate (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c))) =
        permutationUnit L (permutation (inverseFrobenius F L) (commonLevel n) n mu) := by
  apply Units.ext
  ext i j
  obtain ⟨⟨c, i⟩, rfl⟩ :=
    (GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu).surjective i
  obtain ⟨⟨d, j⟩, rfl⟩ :=
    (GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu).surjective j
  rw [blockReindex_entry, permutationUnit_apply]
  have hp : (permutation (inverseFrobenius F L) (commonLevel n) n mu).symm
      (GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu ⟨c, i⟩) =
      GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu
        ⟨c, (finRotate (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c)).symm i⟩ := by
    apply (permutation (inverseFrobenius F L) (commonLevel n) n mu).injective
    rw [Equiv.apply_symm_apply, permutation_index, Equiv.apply_symm_apply]
  rw [hp]
  by_cases hcd : c = d
  · subst d
    simp [Matrix.blockDiagonal'_apply', permutationUnit_apply]
  · have he :
        GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu
          ⟨c, (finRotate (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c)).symm i⟩ ≠
        GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu ⟨d, j⟩ := by
      intro h
      exact hcd (congrArg Sigma.fst
        ((GeometricSourceCycleMatrixR6.indexEquiv (inverseFrobenius F L) (commonLevel n) n mu).injective h))
    simp [Matrix.blockDiagonal'_apply', hcd, he]

theorem inverseTranspose_blocks
    (g : ∀ c : Cycle (inverseFrobenius F L) (commonLevel n) n mu,
      GeneralLinearGroup (Fin (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c)) L) :
    inverseTranspose (blockReindex F L n mu g) =
      blockReindex F L n mu (fun c => inverseTranspose (g c)) := by
  apply Units.ext
  change Matrix.reindex _ _ ((Matrix.blockDiagonal' (fun c => (g c).inv)).transpose) =
    Matrix.reindex _ _ (Matrix.blockDiagonal' (fun c => (g c).inv.transpose))
  rw [Matrix.blockDiagonal'_transpose]

variable (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)

theorem conjugator_frobenius :
    inverseTranspose (coefficients (qFrobeniusEquiv F L)
      (conjugator F K L hquad e hGrove n mu)) =
        (permutationUnit L (permutation (inverseFrobenius F L) (commonLevel n) n mu))⁻¹ *
          conjugator F K L hquad e hGrove n mu := by
  unfold conjugator
  rw [coefficients_blocks, inverseTranspose_blocks, ← permutation_blocks, ← map_inv, ← map_mul]
  congr 1
  funext c
  exact GeometricSourceUnitaryFactorDiagonalizationR8.conjugator_frobenius F K L hquad e hGrove _ _

theorem primal_cocycle :
    (primalConjugator F K L hquad e hGrove n mu)⁻¹ *
      inverseTranspose (coefficients (qFrobeniusEquiv F L)
        (primalConjugator F K L hquad e hGrove n mu)) =
      permutationUnit L (permutation (inverseFrobenius F L) (commonLevel n) n mu) := by
  unfold primalConjugator
  rw [inv_inv, map_inv, map_inv, conjugator_frobenius, _root_.mul_inv_rev, inv_inv]
  group

end Feit.GeometricSourceUnitaryFrobeniusR8

