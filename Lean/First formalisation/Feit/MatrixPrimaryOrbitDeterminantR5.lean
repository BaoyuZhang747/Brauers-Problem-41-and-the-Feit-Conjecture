import Feit.MatrixPrimaryDeterminantR5
import Feit.ScalarOrbitNormProductR5
import Feit.PrimaryOrbitWeightedSumR3
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Regroup the actual matrix determinant by its genuine scalar orbits.
The orbit label must be the already constructed primary partition at each
scalar. Finiteness and the rank bound follow from actual primary support and
the proved weighted dimension sum. No determinant identity is a premise.
-/

noncomputable section
open scoped BigOperators
universe u v
namespace Feit.MatrixPrimaryOrbitDeterminantR5
open MatrixPrimaryPartitionR3 MatrixPrimarySupportR3 MatrixUnitPrimarySupportR3
open MatrixPrimaryDeterminantR5 PrimaryOrbitWeightedSumR3
open BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3
open ScalarOrbitDeterminantNormR5 ScalarOrbitNormProductR5
open NilpotentJordanBasisInputR3

variable (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {K : Type u} [Field K] [IsAlgClosed K]
  {I : Type v} [Fintype I] [DecidableEq I] (g : (Matrix I I K)ˣ)
  (φ : MulAut Kˣ) (label : Orbits φ.toEquiv → YoungDiagram)
  (hlabel : ∀ a, label (Quotient.mk _ a) = primaryPartition hJordan g.val (a : K))

include hlabel

theorem det_eq_prod_orbitNorm
    [Fintype (ScalarSupport (Quotient.mk _) label)] [Fintype (OrbitSupport label)] :
    Matrix.GeneralLinearGroup.det g =
      ∏ q : OrbitSupport label, (orbitNorm φ q.val).val ^ (label q.val).card := by
  classical
  rw [← prod_supported_eq_norms]
  apply Units.ext
  change g.val.det = _
  rw [det_eq_prod_unit_primary hJordan]
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val]
  exact (Fintype.prod_equiv (scalarSupportEquiv hJordan g (Quotient.mk _) label hlabel)
    (fun a => (a.val : K) ^ (label (Quotient.mk _ a.val)).card)
    (fun a => (a.val : K) ^ (primaryPartition hJordan g.val (a.val : K)).card)
    (fun a => by
      change (a.val : K) ^ (label (Quotient.mk _ a.val)).card =
        (a.val : K) ^ (primaryPartition hJordan g.val (a.val : K)).card
      rw [hlabel])).symm

theorem supported_degree_bounds
    [Fintype (ScalarSupport (Quotient.mk _) label)] [Fintype (OrbitSupport label)]
    (q : OrbitSupport label) :
    0 < orbitDegree φ.toEquiv q.val ∧ orbitDegree φ.toEquiv q.val ≤ Fintype.card I := by
  classical
  let := FiniteSupportFiberSumR3.fiberFintype (Quotient.mk _)
    (fun q => (label q).card) q
  have hp : 0 < Nat.card (FiniteSupportFiberSumR3.Fiber (Quotient.mk _) q.val) := by
    apply Nat.card_pos_iff.mpr
    refine ⟨?_, inferInstance⟩
    exact ⟨⟨q.val.out, Quotient.out_eq q.val⟩⟩
  have hs : Nat.card (FiniteSupportFiberSumR3.Fiber (Quotient.mk _) q.val) * (label q.val).card ≤
      ∑ r : OrbitSupport label,
        Nat.card (FiniteSupportFiberSumR3.Fiber (Quotient.mk _) r.val) * (label r.val).card :=
    Finset.single_le_sum
      (f := fun r : OrbitSupport label =>
        Nat.card (FiniteSupportFiberSumR3.Fiber (Quotient.mk _) r.val) * (label r.val).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  rw [weighted_sum hJordan g (Quotient.mk _) label hlabel] at hs
  have hb := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero q.property)).trans hs
  rw [orbit_fiber_card] at hp hb
  exact ⟨hp, hb⟩

theorem det_eq_prod_boundedNorm
    [Fintype (BoundedOrbits φ.toEquiv (Fintype.card I))] :
    Matrix.GeneralLinearGroup.det g =
      ∏ q : BoundedOrbits φ.toEquiv (Fintype.card I),
        (boundedNorm φ q).val ^ (label q.val).card := by
  classical
  let : Fintype (ScalarSupport (Quotient.mk _) label) :=
    (finite_scalar_support hJordan g (Quotient.mk _) label hlabel).fintype
  let : Fintype (OrbitSupport label) :=
    (finite_orbit_support hJordan g (Quotient.mk _) Quotient.mk_surjective label hlabel).fintype
  let emb : OrbitSupport label ↪ BoundedOrbits φ.toEquiv (Fintype.card I) :=
    ⟨fun q => ⟨q.val, supported_degree_bounds hJordan g φ label hlabel q⟩,
      fun _ _ h => Subtype.ext
        (congrArg (fun r : BoundedOrbits φ.toEquiv (Fintype.card I) => r.val) h)⟩
  rw [det_eq_prod_orbitNorm hJordan g φ label hlabel]
  apply Fintype.prod_of_injective emb emb.injective
  · intro q hq
    have hz : (label q.val).card = 0 := by
      by_contra hn
      exact hq ⟨⟨q.val, hn⟩, Subtype.ext rfl⟩
    rw [hz, pow_zero]
  · intro q
    rfl

end Feit.MatrixPrimaryOrbitDeterminantR5
