import Feit.OddUnitaryTraceGramDiagonalR8

/-! The SAME odd-cycle diagonalizing matrix has its actual unitary
Frobenius cocycle. The trace Gram identity and the registered Grove
isometry are composed without an additional form or rationality premise. -/

noncomputable section
open scoped Classical
namespace Feit.OddUnitaryFrobeniusCocycleR8
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open FiniteFieldFixedMatricesR3 OddUnitaryTraceGramDiagonalR8

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (r : ℕ) (hr : 0 < r) (ho : Odd r)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)

theorem gram_unit :
    unitEmbedding e.toRingHom (OddUnitaryTraceGramR6.gram F K L hquad e r hr ho) =
      (inverseTranspose (coefficients (qFrobeniusEquiv F L)
        (eigenbasis F K L hquad e r hr ho)))⁻¹ *
          (permutationUnit L (finRotate r))⁻¹ * eigenbasis F K L hquad e r hr ho := by
  apply Units.ext
  exact gram_matrix F K L hquad e r hr ho

theorem isometry_unit :
    (inverseTranspose (coefficients (qFrobeniusEquiv F L)
      (unitEmbedding e.toRingHom (OddUnitaryStandardEmbeddingR6.isometry F K L hquad e r hr ho hGrove))))⁻¹ *
        unitEmbedding e.toRingHom (OddUnitaryTraceGramR6.gram F K L hquad e r hr ho) *
          unitEmbedding e.toRingHom (OddUnitaryStandardEmbeddingR6.isometry F K L hquad e r hr ho hGrove) = 1 := by
  have hh := congrArg (fun A : Matrix (Fin r) (Fin r) K => A.map e)
    (OddUnitaryStandardEmbeddingR6.isometry_gram F K L hquad e r hr ho hGrove)
  have hm : ((OddUnitaryStandardEmbeddingR6.isometry F K L hquad e r hr ho hGrove).val.map
      (QuadraticFiniteFieldTraceOneR2.sigma F K hquad)).map e =
      ((OddUnitaryStandardEmbeddingR6.isometry F K L hquad e r hr ho hGrove).val.map e).map
        (qFrobeniusEquiv F L) := by
    ext i j
    exact QuadraticScalarFrobeniusR6.embedded_sigma F K L hquad e _
  apply Units.ext
  change (((OddUnitaryStandardEmbeddingR6.isometry F K L hquad e r hr ho hGrove).val.map e).map
      (qFrobeniusEquiv F L)).transpose *
      (OddUnitaryTraceGramR6.gram F K L hquad e r hr ho).val.map e *
      (OddUnitaryStandardEmbeddingR6.isometry F K L hquad e r hr ho hGrove).val.map e = 1
  simpa only [Matrix.map_mul, Matrix.map_one e e.map_zero e.map_one,
    Matrix.transpose_map, hm] using hh

theorem conjugator_eq :
    OddUnitaryInverseCycleDiagonalizationR7.conjugator F K L hquad e r hr ho hGrove =
      eigenbasis F K L hquad e r hr ho *
        unitEmbedding e.toRingHom (OddUnitaryStandardEmbeddingR6.isometry F K L hquad e r hr ho hGrove) := by
  unfold OddUnitaryInverseCycleDiagonalizationR7.conjugator
    OddUnitaryRegularDiagonalizationR7.conjugator eigenbasis
  exact (mul_assoc _ _ _).symm

theorem conjugator_frobenius :
    inverseTranspose (coefficients (qFrobeniusEquiv F L)
      (OddUnitaryInverseCycleDiagonalizationR7.conjugator F K L hquad e r hr ho hGrove)) =
        (permutationUnit L (finRotate r))⁻¹ *
          OddUnitaryInverseCycleDiagonalizationR7.conjugator F K L hquad e r hr ho hGrove := by
  have hh := isometry_unit F K L hquad e r hr ho hGrove
  rw [gram_unit F K L hquad e r hr ho] at hh
  rw [conjugator_eq, map_mul, map_mul]
  apply eq_of_inv_mul_eq_one
  simpa only [_root_.mul_inv_rev, mul_assoc] using hh

def primalConjugator : GeneralLinearGroup (Fin r) L :=
  (OddUnitaryInverseCycleDiagonalizationR7.conjugator F K L hquad e r hr ho hGrove)⁻¹

theorem primal_frobenius :
    inverseTranspose (coefficients (qFrobeniusEquiv F L)
      (primalConjugator F K L hquad e r hr ho hGrove)) =
        primalConjugator F K L hquad e r hr ho hGrove * permutationUnit L (finRotate r) := by
  unfold primalConjugator
  rw [map_inv, map_inv, conjugator_frobenius, _root_.mul_inv_rev, inv_inv]

theorem embedding_diagonal (x : FiniteTorusCharacterFourierR3.fixedTorus
    (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L) r) :
    unitEmbedding e.toRingHom (OddUnitaryStandardEmbeddingR6.embedding F K L hquad e r hr ho hGrove x).val =
      primalConjugator F K L hquad e r hr ho hGrove *
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin r)
          (fun j => (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L)^[j.val] x.val) *
            (primalConjugator F K L hquad e r hr ho hGrove)⁻¹ := by
  rw [primalConjugator, inv_inv,
    ← OddUnitaryInverseCycleDiagonalizationR7.embedding_conjugation F K L hquad e r hr ho hGrove x]
  group

end Feit.OddUnitaryFrobeniusCocycleR8
