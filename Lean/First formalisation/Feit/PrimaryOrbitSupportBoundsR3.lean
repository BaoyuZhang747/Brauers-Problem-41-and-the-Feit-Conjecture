import Feit.FiniteMatrixPrimaryExhaustionR3
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Every orbit carrying an actual nonempty primary partition has positive
cardinality at most the matrix dimension, as a consequence of the derived
weighted exhaustion, not a new bound on the class data. -/

noncomputable section
universe u v w t
namespace Feit.PrimaryOrbitSupportBoundsR3
open FiniteMatrixPrimaryExhaustionR3 FiniteMatrixPrimaryOrbitsR3
open NilpotentJordanBasisInputR3
open scoped BigOperators

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I] (g : (Matrix I I F)ˣ)

theorem linear_degree_pos (q : LinearSupport F L hJordan g) :
    0 < linearOrbitDegree F L q.val := by
  apply Nat.card_pos_iff.mpr
  refine ⟨?_, linear_supported_orbit_finite F L hJordan g q⟩
  obtain ⟨a, ha⟩ := Quotient.exists_rep q.val
  exact ⟨⟨a, ha⟩⟩

theorem linear_degree_le [IsAlgClosed L] (q : LinearSupport F L hJordan g) :
    linearOrbitDegree F L q.val ≤ Fintype.card I := by
  have hs : linearOrbitDegree F L q.val * (linearOrbitPartition F L hJordan g q.val).card ≤
      ∑ r : LinearSupport F L hJordan g, linearOrbitDegree F L r.val *
        (linearOrbitPartition F L hJordan g r.val).card :=
    Finset.single_le_sum (f := fun r : LinearSupport F L hJordan g =>
      linearOrbitDegree F L r.val * (linearOrbitPartition F L hJordan g r.val).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  rw [linear_weighted_exhaustion] at hs
  exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero q.property)).trans hs

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {S : Type v} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths)

theorem unitary_degree_pos (q : UnitarySupport F K L hquad e hJordan lengths g) :
    0 < unitaryOrbitDegree F L q.val := by
  apply Nat.card_pos_iff.mpr
  refine ⟨?_, unitary_supported_orbit_finite F K L hquad e hJordan lengths g q⟩
  obtain ⟨a, ha⟩ := Quotient.exists_rep q.val
  exact ⟨⟨a, ha⟩⟩

theorem unitary_degree_le [IsAlgClosed L] (q : UnitarySupport F K L hquad e hJordan lengths g) :
    unitaryOrbitDegree F L q.val ≤ ∑ s, lengths s := by
  have hs : unitaryOrbitDegree F L q.val *
        (unitaryOrbitPartition F K L hquad e hJordan lengths g q.val).card ≤
      ∑ r : UnitarySupport F K L hquad e hJordan lengths g, unitaryOrbitDegree F L r.val *
        (unitaryOrbitPartition F K L hquad e hJordan lengths g r.val).card :=
    Finset.single_le_sum (f := fun r : UnitarySupport F K L hquad e hJordan lengths g =>
      unitaryOrbitDegree F L r.val *
        (unitaryOrbitPartition F K L hquad e hJordan lengths g r.val).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  rw [unitary_weighted_exhaustion] at hs
  exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero q.property)).trans hs

end Unitary
end Feit.PrimaryOrbitSupportBoundsR3
