import Feit.MultialphabetHLVariableStabilityR6
import Feit.MultialphabetIndexRestrictionR6

/-! The actual matrix primary index commutes with both finite restrictions:
discard scalar orbits above the matrix rank and delete surplus variables.
The underlying scalar quotient and every Young diagram remain unchanged. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
universe u w
namespace Feit.CommonBoundedLinearIndexRestrictionR6
open FiniteScalarFrobeniusOrbitsR3 CommonBoundedLinearPrimaryR6
open MultialphabetIndexRestrictionR6 MultialphabetNormalizedBaseChangeR3

variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (N r : ℕ) (hr : r ≤ N)

def inclusion : LinearOrbits F L r ↪ LinearOrbits F L N where
  toFun o := ⟨o.val, o.property.1, o.property.2.trans hr⟩
  inj' _ _ he := Subtype.ext (congrArg (fun o : LinearOrbits F L N => o.val) he)

@[simp] theorem inclusion_val (o : LinearOrbits F L r) :
    (inclusion F L N r hr o).val = o.val := rfl

@[simp] theorem inclusion_degree (o : LinearOrbits F L r) :
    linearDegree F L (inclusion F L N r hr o) = linearDegree F L o := rfl

theorem omitted_weight (o : LinearOrbits F L N)
    (ho : o ∉ Set.range (inclusion F L N r hr)) : r < linearDegree F L o := by
  by_contra hn
  have hle : linearDegree F L o ≤ r := Nat.le_of_not_gt hn
  apply ho
  exact ⟨⟨o.val,o.property.1,hle⟩,Subtype.ext rfl⟩

variable (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{u,u})

theorem index_restriction (g : (Matrix (Fin r) (Fin r) F)ˣ) :
    MultialphabetHLVariableStabilityR6.indexEquiv (linearDegree F L (n := r)) r N r le_rfl hr
      (restrictIndex (linearDegree F L (n := N)) N r
        (inclusion F L N r hr) (inclusion F L N r hr).injective (omitted_weight F L N r hr)
        (index F L hJordan N r hr g)) = index F L hJordan r r le_rfl g := by
  apply labels_injective (linearDegree F L (n := r)) r r
  rw [MultialphabetHLVariableStabilityR6.indexEquiv_labels]
  funext o
  change labels (linearDegree F L (n := N)) N r (index F L hJordan N r hr g)
      (inclusion F L N r hr o) =
    labels (linearDegree F L (n := r)) r r (index F L hJordan r r le_rfl g) o
  rw [index_labels, index_labels]
  rfl

end Feit.CommonBoundedLinearIndexRestrictionR6
