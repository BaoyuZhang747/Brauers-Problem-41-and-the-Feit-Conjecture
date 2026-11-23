import Feit.PrimaryOrbitSupportBoundsR3
import Feit.FiniteScalarFrobeniusOrbitsR3
import Feit.BoundedOrbitFixedPointSumR3

/-! Actual matrix primary labels on the complete finite scalar-orbit alphabet
of degree at most the matrix dimension. The partition values are unchanged;
vanishing off the genuine primary support and total weighted degree are
proved from the earlier actual primary-space decomposition. -/

noncomputable section
universe u v w t
namespace Feit.BoundedMatrixPrimaryDataR3
open FiniteMatrixPrimaryExhaustionR3 FiniteMatrixPrimaryOrbitsR3 PrimaryOrbitSupportBoundsR3
open NilpotentJordanBasisInputR3 FiniteScalarFrobeniusOrbitsR3
open scoped BigOperators

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I] (g : (Matrix I I F)ˣ)

theorem linear_orbit_card_eq_period (q : linearOrbits F L) :
    linearOrbitDegree F L q = BoundedPermutationOrbitsR3.orbitDegree
      (scalarFrobenius F L).toEquiv q :=
  BoundedOrbitFixedPointSumR3.orbit_fiber_card (scalarFrobenius F L).toEquiv q

def linearData : LinearOrbits F L (Fintype.card I) → YoungDiagram :=
  fun q => linearOrbitPartition F L hJordan g q.val

variable [IsAlgClosed L]

def linearSupportEmbedding : LinearSupport F L hJordan g ↪ LinearOrbits F L (Fintype.card I) where
  toFun q := ⟨q.val, by
    rw [← linear_orbit_card_eq_period F L]
    exact ⟨linear_degree_pos F L hJordan g q, linear_degree_le F L hJordan g q⟩⟩
  inj' _ _ h := Subtype.ext (congrArg (fun q : LinearOrbits F L (Fintype.card I) => q.val) h)

theorem linearData_total_degree :
    (∑ q : LinearOrbits F L (Fintype.card I), linearDegree F L q *
      (linearData F L hJordan g q).card) = Fintype.card I := by
  have heq := Fintype.sum_of_injective (linearSupportEmbedding F L hJordan g)
    (linearSupportEmbedding F L hJordan g).injective
    (fun q => linearOrbitDegree F L q.val * (linearOrbitPartition F L hJordan g q.val).card)
    (fun q => linearDegree F L q * (linearData F L hJordan g q).card) ?_ ?_
  · rw [← heq]
    exact linear_weighted_exhaustion F L hJordan g
  · intro q hq
    have hz : (linearOrbitPartition F L hJordan g q.val).card = 0 := by
      by_contra hn
      apply hq
      exact ⟨⟨q.val, hn⟩, Subtype.ext rfl⟩
    change linearDegree F L q * (linearOrbitPartition F L hJordan g q.val).card = 0
    rw [hz, mul_zero]
  · intro q
    change linearOrbitDegree F L q.val * _ =
      BoundedPermutationOrbitsR3.orbitDegree (scalarFrobenius F L).toEquiv q.val * _
    rw [linear_orbit_card_eq_period]
    rfl

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {S : Type v} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths)

theorem unitary_orbit_card_eq_period (q : unitaryOrbits F L) :
    unitaryOrbitDegree F L q = BoundedPermutationOrbitsR3.orbitDegree
      (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L).toEquiv q :=
  BoundedOrbitFixedPointSumR3.orbit_fiber_card
    (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L).toEquiv q

def unitaryData : UnitaryOrbits F L (∑ s, lengths s) → YoungDiagram :=
  fun q => unitaryOrbitPartition F K L hquad e hJordan lengths g q.val

variable [IsAlgClosed L]

def unitarySupportEmbedding : UnitarySupport F K L hquad e hJordan lengths g ↪
    UnitaryOrbits F L (∑ s, lengths s) where
  toFun q := ⟨q.val, by
    rw [← unitary_orbit_card_eq_period F L]
    exact ⟨unitary_degree_pos F K L hquad e hJordan lengths g q,
      unitary_degree_le F K L hquad e hJordan lengths g q⟩⟩
  inj' _ _ h := Subtype.ext (congrArg (fun q : UnitaryOrbits F L (∑ s, lengths s) => q.val) h)

theorem unitaryData_total_degree :
    (∑ q : UnitaryOrbits F L (∑ s, lengths s), unitaryDegree F L q *
      (unitaryData F K L hquad e hJordan lengths g q).card) = ∑ s, lengths s := by
  have heq := Fintype.sum_of_injective (unitarySupportEmbedding F K L hquad e hJordan lengths g)
    (unitarySupportEmbedding F K L hquad e hJordan lengths g).injective
    (fun q => unitaryOrbitDegree F L q.val *
      (unitaryOrbitPartition F K L hquad e hJordan lengths g q.val).card)
    (fun q => unitaryDegree F L q * (unitaryData F K L hquad e hJordan lengths g q).card) ?_ ?_
  · rw [← heq]
    exact unitary_weighted_exhaustion F K L hquad e hJordan lengths g
  · intro q hq
    have hz : (unitaryOrbitPartition F K L hquad e hJordan lengths g q.val).card = 0 := by
      by_contra hn
      apply hq
      exact ⟨⟨q.val, hn⟩, Subtype.ext rfl⟩
    change unitaryDegree F L q *
      (unitaryOrbitPartition F K L hquad e hJordan lengths g q.val).card = 0
    rw [hz, mul_zero]
  · intro q
    change unitaryOrbitDegree F L q.val * _ =
      BoundedPermutationOrbitsR3.orbitDegree
        (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L).toEquiv q.val * _
    rw [unitary_orbit_card_eq_period]
    rfl

end Unitary
end Feit.BoundedMatrixPrimaryDataR3
