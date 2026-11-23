import Feit.MatrixUnitPrimarySupportR3
import Feit.FiniteSupportFiberSumR3

/-! The weight of a primary orbit is its actual quotient fiber cardinality.
This helper regroups the proved dimension sum; the concrete GL/GU instances
supply their already-constructed orbit label, not an arbitrary class oracle. -/

noncomputable section
universe u v
namespace Feit.PrimaryOrbitWeightedSumR3
open MatrixPrimaryPartitionR3 MatrixPrimarySupportR3 MatrixUnitPrimarySupportR3
open NilpotentJordanBasisInputR3
open scoped BigOperators

variable (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
  (g : (Matrix I I K)ˣ) {Q : Type*} (π : Kˣ → Q) (hπ : Function.Surjective π)
  (label : Q → YoungDiagram)
  (hlabel : ∀ a, label (π a) = primaryPartition hJordan g.val (a : K))

abbrev ScalarSupport := FiniteSupportFiberSumR3.Source π (fun q => (label q).card)
abbrev OrbitSupport := FiniteSupportFiberSumR3.Target (fun q => (label q).card)

include hlabel in
theorem finite_scalar_support : Set.Finite {a : Kˣ | (label (π a)).card ≠ 0} := by
  apply (finite_unit_support hJordan g.val).subset
  intro a ha hb
  apply ha
  rw [hlabel a, hb]
  rfl

include hπ hlabel in
theorem finite_orbit_support : Set.Finite {q | (label q).card ≠ 0} :=
  FiniteSupportFiberSumR3.finite_target π (fun q => (label q).card) hπ
    (finite_scalar_support hJordan g π label hlabel)

def scalarSupportEquiv : ScalarSupport π label ≃ UnitSupport hJordan g.val where
  toFun a := ⟨a.val, by
    intro h
    apply a.property
    change (label (π a.val)).card = 0
    rw [hlabel a.val, h]
    rfl⟩
  invFun a := ⟨a.val, by
    intro h
    apply a.property
    apply (diagram_card_eq_zero _).mp
    rwa [← hlabel a.val]⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype (ScalarSupport π label)] [Fintype (OrbitSupport label)]

include hlabel in
theorem weighted_sum [IsAlgClosed K] :
    (∑ q : OrbitSupport label, Nat.card (FiniteSupportFiberSumR3.Fiber π q.val) *
      (label q.val).card) = Fintype.card I := by
  rw [FiniteSupportFiberSumR3.weighted_sum]
  calc
    _ = ∑ a : UnitSupport hJordan g.val, (primaryPartition hJordan g.val (a.val : K)).card :=
      Fintype.sum_equiv (scalarSupportEquiv hJordan g π label hlabel) _ _
        (fun a => congrArg YoungDiagram.card (hlabel a.val))
    _ = _ := sum_unit_primary_cards hJordan g

end Feit.PrimaryOrbitWeightedSumR3
