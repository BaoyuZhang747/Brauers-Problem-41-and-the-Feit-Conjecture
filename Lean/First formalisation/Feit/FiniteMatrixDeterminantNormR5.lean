import Feit.MatrixPrimaryOrbitDeterminantR5
import Feit.FiniteGreenMatrixValuesR3
import Feit.DeterminantScalarTorusR5

/-! The actual GL determinant and the standard GU determinant, in their
literal scalar tori, are products of minimal scalar-orbit norms raised to
the cardinalities of their canonical primary partitions. The GU embedding
is the very same explicit F-algebra embedding e used to define the labels.
Only the existing general nilpotent Jordan input is retained.
-/

noncomputable section
open scoped BigOperators
universe u v w t
namespace Feit.FiniteMatrixDeterminantNormR5
open MatrixPrimaryPartitionR3 MatrixPrimaryOrbitDeterminantR5
open FiniteFieldFixedMatricesR3 FiniteMatrixPrimaryOrbitsR3
open BoundedMatrixPrimaryDataR3 FiniteScalarFrobeniusOrbitsR3
open FinitePrimaryBasisIndicesR3 FiniteGreenMatrixValuesR3
open ScalarOrbitDeterminantNormR5 DeterminantScalarTorusR5
open NilpotentJordanBasisInputR3

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I] (g : (Matrix I I F)ˣ)

theorem linear_determinant_norms :
    linearUnitsEquiv F L (Matrix.GeneralLinearGroup.det g) =
      ∏ q : LinearOrbits F L (Fintype.card I),
        boundedNorm (scalarFrobenius F L) q ^ (linearData F L hJordan g q).card := by
  apply Subtype.ext
  change Units.map (algebraMap F L).toMonoidHom (Matrix.GeneralLinearGroup.det g) =
    (Subgroup.subtype _) (∏ q : LinearOrbits F L (Fintype.card I),
      boundedNorm (scalarFrobenius F L) q ^ (linearData F L hJordan g q).card)
  rw [map_prod]
  simp only [map_pow]
  have he : Units.map (algebraMap F L).toMonoidHom (Matrix.GeneralLinearGroup.det g) =
      Matrix.GeneralLinearGroup.det (unitEmbedding (algebraMap F L) g) := by
    apply Units.ext
    exact (algebraMap F L).map_det g.val
  rw [he]
  exact det_eq_prod_boundedNorm hJordan (unitEmbedding (algebraMap F L) g)
    (scalarFrobenius F L) (linearOrbitPartition F L hJordan g) (fun _ => rfl)

theorem linear_determinant_index :
    linearUnitsEquiv F L (Matrix.GeneralLinearGroup.det g) =
      ∏ q : LinearOrbits F L (Fintype.card I), boundedNorm (scalarFrobenius F L) q ^
        (labels _ _ (linearIndex F L hJordan g) q).card := by
  rw [labels_linearIndex]
  exact linear_determinant_norms F L hJordan g
end Linear

section Unitary
open FiniteUnitaryEigenKernelProfilesR3 StandardUnitaryPrimaryDataR3
open StandardUnitaryPrimaryDataNR3 CenteredStandardUnitaryGroupR3
open StandardUnitaryDeterminantQuotientR3
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, u}) (n : ℕ)
  (g : standardGU F K hquad n)

theorem unitary_determinant_norms :
    unitaryUnitsEquiv F L K hquad e (determinantHom F K hquad n g) =
      ∏ q : UnitaryOrbits F L n,
        boundedNorm (inverseFrobenius F L) q ^ (standardDataN F K L hquad e hJordan n g q).card := by
  apply Subtype.ext
  change Units.map e.toRingHom.toMonoidHom (determinantHom F K hquad n g).val =
    (Subgroup.subtype _) (∏ q : UnitaryOrbits F L n,
      boundedNorm (inverseFrobenius F L) q ^ (standardDataN F K L hquad e hJordan n g q).card)
  rw [map_prod]
  simp only [map_pow]
  have he : Units.map e.toRingHom.toMonoidHom (determinantHom F K hquad n g).val =
      Matrix.GeneralLinearGroup.det (unitEmbedding e.toRingHom g.val) := by
    apply Units.ext
    exact e.toRingHom.map_det g.val.val
  rw [he]
  have hgen (m : ℕ) (hm : Fintype.card (Fin n) = m) :
      Matrix.GeneralLinearGroup.det (unitEmbedding e.toRingHom g.val) =
        ∏ q : UnitaryOrbits F L m, (boundedNorm (inverseFrobenius F L) q).val ^
          (standardOrbitPartition F K L hquad e hJordan (fun _ : PUnit => n) g q.val).card := by
    subst m
    exact det_eq_prod_boundedNorm hJordan (unitEmbedding e.toRingHom g.val)
      (inverseFrobenius F L)
      (standardOrbitPartition F K L hquad e hJordan (fun _ : PUnit => n) g)
      (standardOrbitPartition_mk F K L hquad e hJordan (fun _ : PUnit => n) g)
  exact hgen n (Fintype.card_fin n)

theorem unitary_determinant_index :
    unitaryUnitsEquiv F L K hquad e (determinantHom F K hquad n g) =
      ∏ q : UnitaryOrbits F L n, boundedNorm (inverseFrobenius F L) q ^
        (labels _ _ (standardIndex F K L hquad e hJordan n g) q).card := by
  rw [labels_standardIndex]
  exact unitary_determinant_norms F K L hquad e hJordan n g
end Unitary

end Feit.FiniteMatrixDeterminantNormR5
