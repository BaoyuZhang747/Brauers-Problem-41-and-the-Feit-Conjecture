import Feit.PrimaryOrbitWeightedSumR3
import Feit.FiniteMatrixPrimaryOrbitsR3

/-! Actual finite GL and signed GU primary labels have finite orbit support.
Over an algebraically closed algebraic ambient field their orbit-size weighted
partition degrees sum to the matrix dimension. The orbit sizes are actual
cardinalities of scalar Frobenius classes. No conjugacy classification is used. -/

noncomputable section
universe u v w t
namespace Feit.FiniteMatrixPrimaryExhaustionR3
open MatrixPrimaryPartitionR3 FiniteMatrixPrimaryOrbitsR3 PrimaryOrbitWeightedSumR3
open NilpotentJordanBasisInputR3 FiniteFieldFixedMatricesR3
open scoped BigOperators

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I] (g : (Matrix I I F)ˣ)

abbrev linearProjection : Lˣ → linearOrbits F L := Quotient.mk _
abbrev LinearSupport := OrbitSupport (linearOrbitPartition F L hJordan g)

def linearOrbitDegree (q : linearOrbits F L) : ℕ :=
  Nat.card (FiniteSupportFiberSumR3.Fiber (linearProjection F L) q)

instance linearScalarSupportFintype :
    Fintype (ScalarSupport (linearProjection F L) (linearOrbitPartition F L hJordan g)) :=
  (finite_scalar_support hJordan (unitEmbedding (algebraMap F L) g)
    (linearProjection F L) (linearOrbitPartition F L hJordan g) (fun _ => rfl)).fintype

instance linearSupportFintype : Fintype (LinearSupport F L hJordan g) :=
  (finite_orbit_support hJordan (unitEmbedding (algebraMap F L) g)
    (linearProjection F L) (Quotient.mk_surjective) (linearOrbitPartition F L hJordan g)
      (fun _ => rfl)).fintype

theorem linear_supported_orbit_finite (q : LinearSupport F L hJordan g) :
    Finite (FiniteSupportFiberSumR3.Fiber (linearProjection F L) q.val) := by
  let := FiniteSupportFiberSumR3.fiberFintype (linearProjection F L)
    (fun q => (linearOrbitPartition F L hJordan g q).card) q
  infer_instance

theorem linear_weighted_exhaustion [IsAlgClosed L] :
    (∑ q : LinearSupport F L hJordan g, linearOrbitDegree F L q.val *
      (linearOrbitPartition F L hJordan g q.val).card) = Fintype.card I :=
  weighted_sum hJordan (unitEmbedding (algebraMap F L) g) (linearProjection F L)
    (linearOrbitPartition F L hJordan g) (fun _ => rfl)

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {S : Type v} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths)

abbrev unitaryProjection : Lˣ → unitaryOrbits F L := Quotient.mk _
abbrev UnitarySupport := OrbitSupport (unitaryOrbitPartition F K L hquad e hJordan lengths g)

def unitaryOrbitDegree (q : unitaryOrbits F L) : ℕ :=
  Nat.card (FiniteSupportFiberSumR3.Fiber (unitaryProjection F L) q)

instance unitaryScalarSupportFintype :
    Fintype (ScalarSupport (unitaryProjection F L)
      (unitaryOrbitPartition F K L hquad e hJordan lengths g)) :=
  (finite_scalar_support hJordan (unitEmbedding e.toRingHom g.val)
    (unitaryProjection F L) (unitaryOrbitPartition F K L hquad e hJordan lengths g)
      (fun _ => rfl)).fintype

instance unitarySupportFintype : Fintype (UnitarySupport F K L hquad e hJordan lengths g) :=
  (finite_orbit_support hJordan (unitEmbedding e.toRingHom g.val)
    (unitaryProjection F L) (Quotient.mk_surjective)
    (unitaryOrbitPartition F K L hquad e hJordan lengths g) (fun _ => rfl)).fintype

theorem unitary_supported_orbit_finite (q : UnitarySupport F K L hquad e hJordan lengths g) :
    Finite (FiniteSupportFiberSumR3.Fiber (unitaryProjection F L) q.val) := by
  let := FiniteSupportFiberSumR3.fiberFintype (unitaryProjection F L)
    (fun q => (unitaryOrbitPartition F K L hquad e hJordan lengths g q).card) q
  infer_instance

theorem unitary_weighted_exhaustion [IsAlgClosed L] :
    (∑ q : UnitarySupport F K L hquad e hJordan lengths g, unitaryOrbitDegree F L q.val *
      (unitaryOrbitPartition F K L hquad e hJordan lengths g q.val).card) =
      ∑ s, lengths s := by
  have h := weighted_sum hJordan (unitEmbedding e.toRingHom g.val) (unitaryProjection F L)
    (unitaryOrbitPartition F K L hquad e hJordan lengths g) (fun _ => rfl)
  simpa only [unitaryOrbitDegree, Fintype.card_sigma, Fintype.card_fin] using h

end Unitary
end Feit.FiniteMatrixPrimaryExhaustionR3
