import Feit.TypeAVaryingTorusReturnR10
import Feit.TypeAOrderedFrameReturnR10
import Feit.PairedCyclicProductToralDomainR9

/-! The literal native unit-coordinate word with arbitrary local torus
permutations has the same ordered monodromy on every coefficient algebra.
Only the internal graph and wrap graph are fixed by the ordered datum. -/
noncomputable section
namespace Feit.TypeAVaryingTorusTupleR10
open TypeAVaryingCyclicReturnR10 TypeAReferenceTorusReturnR9
open TypeAOrderedFrameReturnR10 PairedCyclicProductToralDomainR9
variable {I : Type} (r : ℕ) (e : Fin (r+1)→Equiv.Perm I)

def extend (j : ℕ) : Equiv.Perm I :=
  if h : j<r+1 then e ⟨j,h⟩ else 1

@[simp] theorem extend_val (j : Fin (r+1)) : extend r e j.val=e j := by
  simp only [extend,dif_pos j.isLt]

variable (L : Type) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (A : Type) [CommRing A] [Algebra L A]

theorem unitPower_eq (k : ℕ) (b : Bool) (u : Aˣ) :
    unitPower L p A k b u=u^(SignedPrimeTorusDenominatorR8.signedPrimePower p k b) := by
  change TypeAMonomialTorusChartsR9.unitOperation A
    (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b u=_
  rw [TypeAMonomialTorusBaseChangeR9.unitOperation_scalarPower]
  cases b <;> simp [SignedPrimeTorusDenominatorR8.signedPrimePower,Nat.cast_pow]

variable (k : ℕ) (b epsilon : Bool)

def primal (u : Fin (r+1)→I→Aˣ) : Fin (r+1)→I→Aˣ := fun j i=>
  let h:=CycleFactorReversalR9.previous r j
  unitPower L p A k (arrowGraph r b epsilon h) (u h ((e h).symm i))

def dual (u : Fin (r+1)→I→Aˣ) : Fin (r+1)→I→Aˣ := fun j i=>
  unitPower L p A k (arrowGraph r b epsilon j)
    (u (CycleFactorReversalR9.next r j) (e j i))

theorem primal_eq_right :
    primal r e L p A k b epsilon=
      right (fun j=>tupleAction I Aˣ (extend r e j)
        (SignedPrimeTorusDenominatorR8.signedPrimePower p k b)) r
        (tupleAction I Aˣ (extend r e r)
          (SignedPrimeTorusDenominatorR8.signedPrimePower p k
            (TypeAPrimeGraphWrapChartsR9.wrapGraph (r+1) b epsilon))) := by
  funext u j i
  cases j using Fin.cases <;>
    simp [primal,right,arrowGraph,extend,tupleAction,unitPower_eq] <;> rfl

theorem dual_eq_left :
    dual r e L p A k b epsilon=
      left (fun j=>tupleAction I Aˣ (extend r e j).symm
        (SignedPrimeTorusDenominatorR8.signedPrimePower p k b)) r
        (tupleAction I Aˣ (extend r e r).symm
          (SignedPrimeTorusDenominatorR8.signedPrimePower p k
            (TypeAPrimeGraphWrapChartsR9.wrapGraph (r+1) b epsilon))) := by
  funext u j i
  cases j using Fin.lastCases <;>
    simp [dual,left,arrowGraph,extend,tupleAction,unitPower_eq] <;> rfl

theorem primal_return (u : Fin (r+1)→I→Aˣ) :
    (primal r e L p A k b epsilon)^[r+1] u 0=
      tupleAction I Aˣ (TypeAVaryingTorusReturnR10.permutationPrefix (extend r e) (r+1))
        (SignedPrimeTorusDenominatorR8.signedPrimePower p (k*(r+1)) epsilon) (u 0) := by
  rw [primal_eq_right,right_return]
  exact TypeAVaryingTorusReturnR10.primal_tuple_return (extend r e) Aˣ p k r b epsilon (u 0)

theorem dual_return (u : Fin (r+1)→I→Aˣ) :
    (dual r e L p A k b epsilon)^[r+1] u 0=
      tupleAction I Aˣ (TypeAVaryingTorusReturnR10.permutationPrefix (extend r e) (r+1)).symm
        (SignedPrimeTorusDenominatorR8.signedPrimePower p (k*(r+1)) epsilon) (u 0) := by
  rw [dual_eq_left,left_return]
  exact TypeAVaryingTorusReturnR10.dual_tuple_return (extend r e) Aˣ p k r b epsilon (u 0)

end Feit.TypeAVaryingTorusTupleR10
