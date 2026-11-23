import Feit.GeometricSourceUnitaryFrobeniusR8
import Feit.ClassicalBlockDiagonalTorusR7
import Feit.WeightBlockReversalR7
import Feit.PermutationMatrixAutomorphismsR7

/-! The original odd/even GU profile embedding gives an actual intrinsic
torus pair in the standard unitary rational model. The SAME embedded
quadratic field and Grove isometries determine both conjugators; their
forward and inverse cycle Frobenius equations are proved. -/

noncomputable section
open scoped Classical
namespace Feit.GeometricSourceUnitaryTorusPairR8
open Matrix FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open GeometricSourceProfileCycleCoordinatesR7 GeometricSourceUnitaryDiagonalizationR8
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem unitary_torus_equation (n : ℕ) (v : Equiv.Perm (Fin n))
    (k : GeneralLinearGroup (Fin n) L)
    (hk : inverseTranspose (coefficients (qFrobeniusEquiv F L) k) = k * permutationUnit L v)
    (u : Fin n → Lˣ) :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (k * diagonalUnit L (Fin n) u * k⁻¹)) =
      k * diagonalUnit L (Fin n) (diagonalFrobenius F L n v true u) * k⁻¹ := by
  have hd : permutationUnit L v * inverseTranspose (coefficients (qFrobeniusEquiv F L)
      (diagonalUnit L (Fin n) u)) * (permutationUnit L v)⁻¹ =
        diagonalUnit L (Fin n) (diagonalFrobenius F L n v true u) := by
    rw [← reindex_units_eq_conjugation]
    exact ClassicalBlockDiagonalTorusR7.matrixFrobenius_diagonal F L n v true u
  simp only [map_mul, map_inv]
  rw [hk]
  calc
    _ = k * (permutationUnit L v * inverseTranspose (coefficients (qFrobeniusEquiv F L)
        (diagonalUnit L (Fin n) u)) * (permutationUnit L v)⁻¹) * k⁻¹ := by group
    _ = _ := by rw [hd]

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (n : ℕ) (hn : 0 < n) (mu : UnitaryLabels F L n)

def datum : BlockDatum F L :=
  ClassicalBlockConcreteDatumR7.blockDatum F L n hn (Equiv.refl _) true
    (fun _ => 0) (fun _ _ => Iff.rfl)

def reversal : Equiv.Perm (Fin n) :=
  WeightBlockReversalR7.reversal (Fin n) (fun _ => (0 : ℤ))
    (permutation (inverseFrobenius F L) (commonLevel n) n mu) (fun _ _ => Iff.rfl)

def dualConjugator : GeneralLinearGroup (Fin n) L :=
  primalConjugator F K L hquad e hGrove n mu * (permutationUnit L (reversal F L n mu))⁻¹

theorem primal_frobenius :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (primalConjugator F K L hquad e hGrove n mu)) =
      primalConjugator F K L hquad e hGrove n mu *
        permutationUnit L (permutation (inverseFrobenius F L) (commonLevel n) n mu) := by
  have hh := congrArg (fun z => primalConjugator F K L hquad e hGrove n mu * z)
    (GeometricSourceUnitaryFrobeniusR8.primal_cocycle F L n mu K hquad e hGrove)
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hh

theorem dual_frobenius :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (dualConjugator F L K hquad e hGrove n mu)) =
      dualConjugator F L K hquad e hGrove n mu *
        permutationUnit L (permutation (inverseFrobenius F L) (commonLevel n) n mu).symm := by
  have hr := WeightBlockReversalR7.reversal_conjugates (Fin n) (fun _ => (0 : ℤ))
    (permutation (inverseFrobenius F L) (commonLevel n) n mu) (fun _ _ => Iff.rfl)
  have hp := congrArg (Matrix.permMatrixHom (R := L) (n := Fin n)).toHomUnits hr
  simp only [map_mul, map_inv] at hp
  change permutationUnit L (reversal F L n mu) *
      permutationUnit L (permutation (inverseFrobenius F L) (commonLevel n) n mu) *
        (permutationUnit L (reversal F L n mu))⁻¹ =
      (permutationUnit L (permutation (inverseFrobenius F L) (commonLevel n) n mu))⁻¹ at hp
  have hi : permutationUnit L
      (permutation (inverseFrobenius F L) (commonLevel n) n mu).symm =
      (permutationUnit L (permutation (inverseFrobenius F L) (commonLevel n) n mu))⁻¹ :=
    map_inv (Matrix.permMatrixHom (R := L) (n := Fin n)).toHomUnits _
  unfold dualConjugator
  simp only [map_mul, map_inv, PermutationMatrixAutomorphismsR7.coefficients_permutation,
    PermutationMatrixAutomorphismsR7.inverseTranspose_permutation]
  rw [primal_frobenius, hi, ← hp]
  group

def torusPair : TorusPair F L (datum F L n hn) false where
  primalConjugator := GeometricSourceUnitaryDiagonalizationR8.primalConjugator F K L hquad e hGrove n mu
  dualConjugator := dualConjugator F L K hquad e hGrove n mu
  permutation := permutation (inverseFrobenius F L) (commonLevel n) n mu
  primal_equation u := unitary_torus_equation F L n _ _ (primal_frobenius F L K hquad e hGrove n mu) u
  dual_equation u := unitary_torus_equation F L n _ _ (dual_frobenius F L K hquad e hGrove n mu) u
  lower_primal h := Bool.noConfusion h
  lower_dual h := Bool.noConfusion h

theorem original_embedding_mem_torus
    (x : GeometricSourceTorusTermsR6.Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    unitEmbedding e.toRingHom (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val ∈
      torusConjugate L n (torusPair F L K hquad e hGrove n hn mu).primalConjugator := by
  refine ⟨diagonalUnit L (Fin n)
    (primalTuple (inverseFrobenius F L) (commonLevel n) n mu x),
    ClassicalBlockDiagonalTorusR7.diagonal_mem_torus L n _, ?_⟩
  exact (GeometricSourceUnitaryDiagonalizationR8.embedding_diagonal F K L hquad e hGrove n mu x).symm

end Feit.GeometricSourceUnitaryTorusPairR8
