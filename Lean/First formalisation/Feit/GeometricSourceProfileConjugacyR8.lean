import Feit.GeometricSourceProfileSpectrumR8
import Feit.SourceParameterReindexR7

/-! The actual profile dual tuple is conjugate to the ORIGINAL scalar-label
matrix by a constructed eigenvalue-preserving permutation. This is geometric
matrix conjugacy; rational conjugacy requires its separate Lang correction. -/
noncomputable section
open scoped Classical
namespace Feit.GeometricSourceProfileConjugacyR8
open Matrix FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 GeometricSourceScalarFactorsR7
open GeometricSourceProfileCycleCoordinatesR7 SourceScalarDualOrbitsR5
open ScalarLabelProjectiveCentralizerR6 ProjectiveDiagonalCentralizerR6
open MatrixPermutationConjugationR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (hpower : ∀ r : ℕ, 0 < r → Q ^ r ≠ 1 ∧ Q ^ r ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]
local instance torusFintype : Fintype (fixedTorus φ m) := Fintype.ofFinite _
variable (alpha : ScalarLabels L φ m n)
  (gamma : Profile φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha))

def tuple : Fin n → Lˣ :=
  dualTuple φ m n
    (profileLabel φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma)
    (factorScalar F L p ψ φ Q hφ hQ hpower m hm n
      (profileLabel φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma))

def indexEquiv : ScalarLabelProjectiveCentralizerR6.Index L φ m n alpha ≃ Fin n :=
  Equiv.ofFiberEquiv (fun x : Lˣ => Fintype.equivOfCardEq
    ((ScalarLabelProjectiveCentralizerR6.multiplicity_eq L φ m n alpha x).trans
      (GeometricSourceProfileSpectrumR8.multiplicity F L p ψ φ Q hφ hQ hpower m hm n alpha gamma x).symm))

theorem indexEquiv_eigenvalue (i : ScalarLabelProjectiveCentralizerR6.Index L φ m n alpha) :
    tuple F L p ψ φ Q hφ hQ hpower m hm n alpha gamma
      (indexEquiv F L p ψ φ Q hφ hQ hpower m hm n alpha gamma i) =
        eigenvalue L φ m n alpha i := Equiv.ofFiberEquiv_map _ i

theorem matrix_reindex :
    SourceParameterReindexR7.matrixEquiv _ (Fin n) L
      (indexEquiv F L p ψ φ Q hφ hQ hpower m hm n alpha gamma)
      (matrix L φ m n alpha) =
        diagonalUnit L (Fin n) (tuple F L p ψ φ Q hφ hQ hpower m hm n alpha gamma) := by
  rw [matrix, SourceParameterReindexR7.diagonal]
  congr 1
  funext i
  exact (indexEquiv_eigenvalue F L p ψ φ Q hφ hQ hpower m hm n alpha gamma
    ((indexEquiv F L p ψ φ Q hφ hQ hpower m hm n alpha gamma).symm i)).symm.trans
      (congrArg (tuple F L p ψ φ Q hφ hQ hpower m hm n alpha gamma)
        (Equiv.apply_symm_apply _ _))

theorem exists_permutation_conjugacy
    (a : ScalarLabelProjectiveCentralizerR6.Index L φ m n alpha ≃ Fin n) :
    ∃ v : Equiv.Perm (Fin n), permutationUnit L v *
      SourceParameterReindexR7.matrixEquiv _ (Fin n) L a (matrix L φ m n alpha) *
        (permutationUnit L v)⁻¹ =
          diagonalUnit L (Fin n) (tuple F L p ψ φ Q hφ hQ hpower m hm n alpha gamma) := by
  let b := indexEquiv F L p ψ φ Q hφ hQ hpower m hm n alpha gamma
  refine ⟨a.symm.trans b, ?_⟩
  rw [← reindex_units_eq_conjugation]
  have he : Units.mapEquiv (Matrix.reindexRingEquiv L (a.symm.trans b)).toMulEquiv
      (SourceParameterReindexR7.matrixEquiv _ (Fin n) L a (matrix L φ m n alpha)) =
        SourceParameterReindexR7.matrixEquiv _ (Fin n) L b (matrix L φ m n alpha) := by
    apply Units.ext
    ext i j
    change (matrix L φ m n alpha).val
      (a.symm (a (b.symm i))) (a.symm (a (b.symm j))) =
        (matrix L φ m n alpha).val (b.symm i) (b.symm j)
    simp only [Equiv.symm_apply_apply]
  exact he.trans (matrix_reindex F L p ψ φ Q hφ hQ hpower m hm n alpha gamma)

end Feit.GeometricSourceProfileConjugacyR8
