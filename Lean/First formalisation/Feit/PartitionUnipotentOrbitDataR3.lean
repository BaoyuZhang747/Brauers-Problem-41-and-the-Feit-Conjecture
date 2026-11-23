import Feit.PartitionLinearPrimaryR3
import Feit.PartitionUnitaryPrimaryR3
import Feit.StandardUnitaryPrimaryDataNR3

/-! The genuine primary data of the constructed all-partition unipotents is
supported at the singleton scalar orbit of one. Both the complete orbit
space and its full bounded alphabet are used, not a chosen class label. -/

noncomputable section
universe u w t
namespace Feit.PartitionUnipotentOrbitDataR3
open PartitionJordanStringsR3 MatrixPrimaryPartitionR3 NilpotentJordanBasisInputR3
open FiniteMatrixPrimaryOrbitsR3 BoundedMatrixPrimaryDataR3 FiniteScalarFrobeniusOrbitsR3
open StandardUnitaryPrimaryDataNR3
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem orbit_eq_one_iff {G : Type*} [Group G] (φ : G ≃* G) (a : G) :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid φ.toEquiv) a = Quotient.mk _ 1) ↔ a = 1 := by
  constructor
  · intro h
    exact (Quotient.exact h).eq_of_right (map_one φ)
  · rintro rfl
    rfl

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (hJordan : NilpotentJordanBasisInput.{u, u}) (n : ℕ) (π : PartitionOf n)

theorem linearOrbitPartition_eq (q : linearOrbits F L) :
    linearOrbitPartition F L hJordan (PartitionLinearPrimaryR3.linearElement F n π) q =
      if q = Quotient.mk _ 1 then π.val else ⊥ := by
  classical
  induction q using Quotient.inductionOn with
  | _ a =>
    rw [linearOrbitPartition_mk]
    simp only [orbit_eq_one_iff]
    by_cases ha : a = 1
    · subst a
      rw [if_pos rfl, Units.val_one]
      exact PartitionLinearPrimaryR3.primary_one F n π L (algebraMap F L) hJordan
    · rw [if_neg ha]
      exact PartitionLinearPrimaryR3.primary_ne_one F n π L (algebraMap F L) hJordan
        (a : L) (fun h => ha (Units.ext h))

theorem linearData_eq (q : LinearOrbits F L (Fintype.card (Fin n))) :
    linearData F L hJordan (PartitionLinearPrimaryR3.linearElement F n π) q =
      if q.val = Quotient.mk _ 1 then π.val else ⊥ :=
  linearOrbitPartition_eq F L hJordan n π q.val

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, u}) (μ : YoungDiagram)

theorem unitaryOrbitPartition_eq (q : unitaryOrbits F L) :
    unitaryOrbitPartition F K L hquad e hJordan (lengths μ)
      (PartitionUnitaryPrimaryR3.signedElement F K hquad μ) q =
      if q = Quotient.mk _ 1 then μ else ⊥ := by
  classical
  induction q using Quotient.inductionOn with
  | _ a =>
    rw [unitaryOrbitPartition_mk]
    simp only [orbit_eq_one_iff]
    by_cases ha : a = 1
    · subst a
      rw [if_pos rfl, Units.val_one]
      exact PartitionUnitaryPrimaryR3.primary_one F K hquad μ L e.toRingHom hJordan
    · rw [if_neg ha]
      exact PartitionUnitaryPrimaryR3.primary_ne_one F K hquad μ L e.toRingHom hJordan
        (a : L) (fun h => ha (Units.ext h))

theorem unitaryData_eq (q : UnitaryOrbits F L (∑ s, lengths μ s)) :
    unitaryData F K L hquad e hJordan (lengths μ)
      (PartitionUnitaryPrimaryR3.signedElement F K hquad μ) q =
      if q.val = Quotient.mk _ 1 then μ else ⊥ :=
  unitaryOrbitPartition_eq F K L hquad e hJordan μ q.val

theorem standardDataN_eq (q : UnitaryOrbits F L (∑ s, lengths μ s)) :
    standardDataN F K L hquad e hJordan (∑ s, lengths μ s)
      (PartitionUnitaryPrimaryR3.standardElement F K hquad μ) q =
      if q.val = Quotient.mk _ 1 then μ else ⊥ := by
  classical
  obtain ⟨a, ha⟩ := Quotient.exists_rep q.val
  rw [standardDataN_value F K L hquad e hJordan _ _ q a ha, ← ha]
  simp only [orbit_eq_one_iff]
  by_cases h : a = 1
  · subst a
    rw [if_pos rfl, Units.val_one]
    exact PartitionUnitaryPrimaryR3.standard_primary_one F K hquad μ L hJordan e
  · rw [if_neg h]
    exact PartitionUnitaryPrimaryR3.standard_primary_ne_one F K hquad μ L hJordan e
      (a : L) (fun hv => h (Units.ext hv))

end Unitary
end Feit.PartitionUnipotentOrbitDataR3
