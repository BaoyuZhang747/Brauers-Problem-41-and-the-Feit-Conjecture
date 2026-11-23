import Feit.BoundedMatrixPrimaryConjugacyR3
import Feit.MatrixPrimaryReindexR3
import Feit.CenteredStandardUnitaryGroupR3

/-! The actual signed-to-standard Gram isometry preserves primary partitions.
Thus the transported standard GU labels are literally the canonical primary
partitions of its own matrix, not merely an opaque transported class map.
Finite string indices here are ordinary Type, as for the manuscript partitions. -/

noncomputable section
universe u w t
namespace Feit.StandardUnitaryPrimaryDataR3
open MatrixPrimaryPartitionR3 MatrixPrimaryReindexR3 BoundedMatrixPrimaryConjugacyR3
open FiniteMatrixPrimaryOrbitsR3 BoundedMatrixPrimaryDataR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3
open CenteredHermitianStandardIsometryR3 HermitianIsometryGroupEquivR3
open FiniteScalarFrobeniusOrbitsR3
open scoped BigOperators

variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, u})
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem primaryPartition_standardUnitaryEquiv
    (g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths) (a : L) :
    primaryPartition hJordan ((standardUnitaryEquiv F K hquad lengths g).val.val.map e) a =
      primaryPartition hJordan (g.val.val.map e) a := by
  rw [standardUnitaryEquiv_val]
  change primaryPartition hJordan
    (Matrix.reindex (standardIndexEquiv lengths) (standardIndexEquiv lengths)
      (((sourceIsometry F K hquad lengths)⁻¹ * g.val * sourceIsometry F K hquad lengths).val.map e)) a = _
  rw [primaryPartition_reindex]
  have h := mapped_primary_conjugate hJordan e.toRingHom
    (sourceIsometry F K hquad lengths)⁻¹ g.val a
  rw [inv_inv] at h
  exact h

def standardOrbitPartition (g : standardGU F K hquad (∑ s, lengths s)) : unitaryOrbits F L → YoungDiagram :=
  unitaryOrbitPartition F K L hquad e hJordan lengths
    ((standardUnitaryEquiv F K hquad lengths).symm g)

theorem standardOrbitPartition_mk (g : standardGU F K hquad (∑ s, lengths s)) (a : Lˣ) :
    standardOrbitPartition F K L hquad e hJordan lengths g (Quotient.mk _ a) =
      primaryPartition hJordan (g.val.val.map e) (a : L) := by
  have h := primaryPartition_standardUnitaryEquiv F K L hquad e hJordan lengths
    ((standardUnitaryEquiv F K hquad lengths).symm g) (a : L)
  change primaryPartition hJordan
    (((standardUnitaryEquiv F K hquad lengths).symm g).val.val.map e) (a : L) = _
  simpa only [MulEquiv.apply_symm_apply] using h.symm

def standardData (g : standardGU F K hquad (∑ s, lengths s)) :
    UnitaryOrbits F L (∑ s, lengths s) → YoungDiagram :=
  fun q => standardOrbitPartition F K L hquad e hJordan lengths g q.val

theorem standardData_value (g : standardGU F K hquad (∑ s, lengths s))
    (q : UnitaryOrbits F L (∑ s, lengths s)) (a : Lˣ)
    (ha : Quotient.mk _ a = q.val) :
    standardData F K L hquad e hJordan lengths g q =
      primaryPartition hJordan (g.val.val.map e) (a : L) := by
  change standardOrbitPartition F K L hquad e hJordan lengths g q.val = _
  rw [← ha, standardOrbitPartition_mk]

theorem standardData_total_degree [IsAlgClosed L]
    (g : standardGU F K hquad (∑ s, lengths s)) :
    (∑ q : UnitaryOrbits F L (∑ s, lengths s), unitaryDegree F L q *
      (standardData F K L hquad e hJordan lengths g q).card) = ∑ s, lengths s :=
  unitaryData_total_degree F K L hquad e hJordan lengths
    ((standardUnitaryEquiv F K hquad lengths).symm g)

theorem standardData_conjugate (c g : standardGU F K hquad (∑ s, lengths s)) :
    standardData F K L hquad e hJordan lengths (c * g * c⁻¹) =
      standardData F K L hquad e hJordan lengths g := by
  change unitaryData F K L hquad e hJordan lengths
    ((standardUnitaryEquiv F K hquad lengths).symm (c * g * c⁻¹)) = _
  rw [map_mul, map_mul, map_inv]
  exact unitaryData_conjugate F K L hquad e hJordan lengths _ _

end Feit.StandardUnitaryPrimaryDataR3
