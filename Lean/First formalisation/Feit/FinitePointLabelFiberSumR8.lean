import Feit.FinitePointPartitionLabelsR6

/-! Expand the original bounded orbit labels into their actual point
fibres, retaining the partition size at every point. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FinitePointLabelFiberSumR8
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
variable {X : Type*} [Finite X] (v : Equiv.Perm X) (n : ℕ)
local instance pointFintype : Fintype X := Fintype.ofFinite _
local instance orbitFintype : Fintype (Orbits v) := Fintype.ofFinite _
local instance boundedFinite : Finite (BoundedOrbits v n) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance boundedFintype : Fintype (BoundedOrbits v n) := Fintype.ofFinite _

theorem weighted_sum (alpha : Labels v n) (g : X → ℕ) :
    (∑ o : BoundedOrbits v n, (alpha.val o).card *
      ∑ y : {y : X // (Quotient.mk _ y : Orbits v) = o.val}, g y.val) =
        ∑ x : X, (points v alpha x).card * g x := by
  calc
    _ = ∑ o : Orbits v, (extend v alpha o).card *
        ∑ y : {y : X // (Quotient.mk _ y : Orbits v) = o}, g y.val := by
      apply Fintype.sum_of_injective (fun o : BoundedOrbits v n => o.val)
        Subtype.val_injective
      · intro o ho
        have hn : ¬(0 < orbitDegree v o ∧ orbitDegree v o ≤ n) :=
          fun h => ho ⟨⟨o,h⟩,rfl⟩
        simp only [extend, dif_neg hn]
        change (0 : ℕ) * _ = 0
        exact zero_mul _
      · intro o
        rw [extend_apply]
    _ = ∑ o : Orbits v, ∑ y : {y : X // (Quotient.mk _ y : Orbits v) = o},
        (points v alpha y.val).card * g y.val := by
      apply Finset.sum_congr rfl
      intro o _
      have he (y : {y : X // (Quotient.mk _ y : Orbits v) = o}) :
          points v alpha y.val = extend v alpha o := congrArg (extend v alpha) y.property
      simp only [he, Finset.mul_sum]
    _ = _ := Fintype.sum_fiberwise (fun x : X => (Quotient.mk _ x : Orbits v))
      (fun x => (points v alpha x).card * g x)

end Feit.FinitePointLabelFiberSumR8
