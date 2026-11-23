import Feit.SourceSingleStringFullGreenR6
import Feit.MatrixPrimaryReindexR3

/-! The original full-dual GL formula is unchanged by the actual matrix
coordinate equivalence. Canonical primary partitions prove the common-rank
index equality, including all cardinality transports. In particular the
fixed canonical character pulled back to centered coordinates evaluates as
the literal raw-matrix Green value, without a character-comparison premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.FullGreenLinearReindexR6
open FiniteMatrixPrimaryOrbitsR3 FiniteScalarFrobeniusOrbitsR3
open FiniteTorusDualLabelsR3 FinitePrimaryBasisIndicesR3 BoundedMatrixPrimaryDataR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem orbitPartition_reindex (e : I ≃ J) (g : (Matrix I I F)ˣ) :
    linearOrbitPartition F L hJordan (HermitianIsometryGroupEquivR3.unitReindex e g) =
      linearOrbitPartition F L hJordan g := by
  funext q
  refine Quotient.inductionOn q ?_
  intro z
  change MatrixPrimaryPartitionR3.primaryPartition hJordan
    ((HermitianIsometryGroupEquivR3.unitReindex e g).val.map (algebraMap F L)) z.val = _
  have hm : (HermitianIsometryGroupEquivR3.unitReindex e g).val.map (algebraMap F L) =
      Matrix.reindex e e (g.val.map (algebraMap F L)) := rfl
  rw [hm, MatrixPrimaryReindexR3.primaryPartition_reindex]
  rfl

def dataAt (n : ℕ) (g : (Matrix I I F)ˣ) : LinearOrbits F L n → YoungDiagram :=
  fun q => linearOrbitPartition F L hJordan g q.val

theorem dataAt_total (n : ℕ) (hn : Fintype.card I = n) (g : (Matrix I I F)ˣ) :
    (∑ q, linearDegree F L q * (dataAt F L hJordan n g q).card) = n := by
  subst n
  exact linearData_total_degree F L hJordan g

def indexAt (n : ℕ) (hn : Fintype.card I = n) (g : (Matrix I I F)ˣ) :
    Index (linearDegree F L (n := n)) n :=
  index _ _ (dataAt F L hJordan n g) (fun q => (linearDegree_bounds F L q).1)
    (dataAt_total F L hJordan n hn g)

theorem indexAt_reindex (e : I ≃ J) (n : ℕ)
    (hi : Fintype.card I = n) (hj : Fintype.card J = n) (g : (Matrix I I F)ˣ) :
    indexAt F L hJordan n hj (HermitianIsometryGroupEquivR3.unitReindex e g) =
      indexAt F L hJordan n hi g := by
  apply index_eq_of_data_eq
  funext q
  exact congrFun (orbitPartition_reindex F L hJordan e g) q.val

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem coordinateAt_eq_value (n : ℕ) (hn : Fintype.card I = n)
    (label : LinearLabels F L n) (g : (Matrix I I F)ˣ) :
    FiniteDualGreenCoordinatesR3.linearCoordinate h hb F L n label (indexAt F L hJordan n hn g) =
      FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan
        (cast (congrArg (LinearLabels F L) hn.symm) label) g := by
  subst n
  rfl

theorem linearValue_reindex (e : I ≃ J) (n : ℕ)
    (hi : Fintype.card I = n) (hj : Fintype.card J = n)
    (label : LinearLabels F L n) (g : (Matrix I I F)ˣ) :
    FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan
        (cast (congrArg (LinearLabels F L) hj.symm) label)
        (HermitianIsometryGroupEquivR3.unitReindex e g) =
      FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan
        (cast (congrArg (LinearLabels F L) hi.symm) label) g := by
  rw [← coordinateAt_eq_value F L hJordan h hb n hj,
    ← coordinateAt_eq_value F L hJordan h hb n hi, indexAt_reindex]

variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (n : ℕ) (hn : 0 < n) (hsize : ∑ s, lengths s = n)

include hsize in
theorem centered_card : Fintype.card (CenteredJordanSumR2.Index lengths) = n := by
  simpa only [CenteredJordanSumR2.Index, Fintype.card_sigma, Fintype.card_fin] using hsize

theorem originalCharacter_apply (label : LinearLabels F L n)
    (g : (Matrix (CenteredJordanSumR2.Index lengths) (CenteredJordanSumR2.Index lengths) F)ˣ) :
    SourceSingleStringFullGreenR6.linearCharacter h hb hJordan hGL F L lengths n hn hsize label g =
      FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan
        (cast (congrArg (LinearLabels F L) (centered_card lengths n hsize).symm) label) g := by
  rw [SourceSingleStringFullGreenR6.linearCharacter, VirtualFiberProduct.pullbackIrr_apply,
    FullGreenFormulaCharactersR4.linearCharacter_apply]
  exact linearValue_reindex F L hJordan h hb (StandardLinearInductionR3.indexEquiv lengths n hsize)
    n (centered_card lengths n hsize) (Fintype.card_fin n) label g

end Feit.FullGreenLinearReindexR6
