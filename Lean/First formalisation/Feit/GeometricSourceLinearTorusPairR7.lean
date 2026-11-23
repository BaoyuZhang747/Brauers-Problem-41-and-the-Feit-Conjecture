import Feit.GeometricSourceLinearFrobeniusR7
import Feit.ClassicalBlockDiagonalTorusR7
import Feit.WeightBlockReversalR7
import Feit.PermutationMatrixAutomorphismsR7

/-! The actual original GL profile torus supplies an intrinsic torus pair
in the standard split rational model. Both conjugators and both Frobenius
equations are constructed. The dual conjugator uses an actual reversal of
the profile permutation. No toral character or DL column is postulated. -/

noncomputable section
open scoped Classical
namespace Feit.GeometricSourceLinearTorusPairR7
open Matrix FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open GeometricSourceProfileCycleCoordinatesR7 GeometricSourceLinearDiagonalizationR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem coefficient_torus_equation (n : ℕ) (v : Equiv.Perm (Fin n))
    (k : GeneralLinearGroup (Fin n) L)
    (hk : coefficients (qFrobeniusEquiv F L) k = k * permutationUnit L v)
    (u : Fin n → Lˣ) :
    coefficients (qFrobeniusEquiv F L) (k * diagonalUnit L (Fin n) u * k⁻¹) =
      k * diagonalUnit L (Fin n) (diagonalFrobenius F L n v false u) * k⁻¹ := by
  have hd : permutationUnit L v * coefficients (qFrobeniusEquiv F L)
      (diagonalUnit L (Fin n) u) * (permutationUnit L v)⁻¹ =
        diagonalUnit L (Fin n) (diagonalFrobenius F L n v false u) := by
    rw [← reindex_units_eq_conjugation]
    exact ClassicalBlockDiagonalTorusR7.matrixFrobenius_diagonal F L n v false u
  rw [map_mul, map_mul, map_inv, hk]
  calc
    _ = k * (permutationUnit L v * coefficients (qFrobeniusEquiv F L)
        (diagonalUnit L (Fin n) u) * (permutationUnit L v)⁻¹) * k⁻¹ := by group
    _ = _ := by rw [hd]

variable (n : ℕ) (hn : 0 < n) (mu : LinearLabels F L n)

def datum : BlockDatum F L :=
  ClassicalBlockConcreteDatumR7.blockDatum F L n hn (Equiv.refl _) false
    (fun _ => 0) (fun _ _ => Iff.rfl)

def reversal : Equiv.Perm (Fin n) :=
  WeightBlockReversalR7.reversal (Fin n) (fun _ => (0 : ℤ))
    (permutation (scalarFrobenius F L) (commonLevel n) n mu) (fun _ _ => Iff.rfl)

def dualConjugator : GeneralLinearGroup (Fin n) L :=
  primalConjugator F L n mu * (permutationUnit L (reversal F L n mu))⁻¹

theorem primal_frobenius :
    coefficients (qFrobeniusEquiv F L) (primalConjugator F L n mu) =
      primalConjugator F L n mu *
        permutationUnit L (permutation (scalarFrobenius F L) (commonLevel n) n mu) := by
  have hh := congrArg (fun z => primalConjugator F L n mu * z)
    (GeometricSourceLinearFrobeniusR7.primal_cocycle F L n mu)
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hh

theorem dual_frobenius :
    coefficients (qFrobeniusEquiv F L) (dualConjugator F L n mu) =
      dualConjugator F L n mu *
        permutationUnit L (permutation (scalarFrobenius F L) (commonLevel n) n mu).symm := by
  have hr := WeightBlockReversalR7.reversal_conjugates (Fin n) (fun _ => (0 : ℤ))
    (permutation (scalarFrobenius F L) (commonLevel n) n mu) (fun _ _ => Iff.rfl)
  have hp := congrArg (Matrix.permMatrixHom (R := L) (n := Fin n)).toHomUnits hr
  simp only [map_mul, map_inv] at hp
  change permutationUnit L (reversal F L n mu) *
      permutationUnit L (permutation (scalarFrobenius F L) (commonLevel n) n mu) *
        (permutationUnit L (reversal F L n mu))⁻¹ =
      (permutationUnit L (permutation (scalarFrobenius F L) (commonLevel n) n mu))⁻¹ at hp
  have hi : permutationUnit L
      (permutation (scalarFrobenius F L) (commonLevel n) n mu).symm =
      (permutationUnit L (permutation (scalarFrobenius F L) (commonLevel n) n mu))⁻¹ :=
    map_inv (Matrix.permMatrixHom (R := L) (n := Fin n)).toHomUnits _
  unfold dualConjugator
  rw [map_mul, map_inv, PermutationMatrixAutomorphismsR7.coefficients_permutation,
    primal_frobenius, hi, ← hp]
  group

def torusPair : TorusPair F L (datum F L n hn) false where
  primalConjugator := GeometricSourceLinearDiagonalizationR7.primalConjugator F L n mu
  dualConjugator := dualConjugator F L n mu
  permutation := permutation (scalarFrobenius F L) (commonLevel n) n mu
  primal_equation u := coefficient_torus_equation F L n _ _ (primal_frobenius F L n mu) u
  dual_equation u := coefficient_torus_equation F L n _ _ (dual_frobenius F L n mu) u
  lower_primal h := Bool.noConfusion h
  lower_dual h := Bool.noConfusion h

theorem original_embedding_mem_torus
    (x : GeometricSourceTorusTermsR6.Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    unitEmbedding (algebraMap F L) (GeometricSourceLinearTorusR6.embedding F L n mu x) ∈
      torusConjugate L n (torusPair F L n hn mu).primalConjugator := by
  refine ⟨diagonalUnit L (Fin n)
    (primalTuple (scalarFrobenius F L) (commonLevel n) n mu x),
    ClassicalBlockDiagonalTorusR7.diagonal_mem_torus L n _, ?_⟩
  exact (GeometricSourceLinearDiagonalizationR7.embedding_diagonal F L n mu x).symm

end Feit.GeometricSourceLinearTorusPairR7
