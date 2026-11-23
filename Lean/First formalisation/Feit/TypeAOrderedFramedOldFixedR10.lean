import Feit.TypeAFramedFixedTransportR10
import Feit.TypeAOrderedOldFixedR10
import Feit.TypeAProjectiveDualWordR9

/-! The actual ordered framed primal and opposite dual fixed groups map to
SAME old BlockDatum rational groups by unchanged coordinate zero. The
conjugation and return maps are derived from the concrete arrays. -/
noncomputable section
namespace Feit.TypeAOrderedFramedOldFixedR10
open Matrix LangFixedTransporterR3 ClassicalBlockRationalDLInterfaceR7
open TypeACyclicFixedEquivR10 TypeACyclicMatrixRestrictionsR10
open TypeAOrderedFrameReturnR10
open CycleFactorReversalR9 (previous)
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (r k : ℕ) (b : Bool) (v : Equiv.Perm (Fin D.n))
  (H : Fin (r+1)→MatrixGL L D.n)

def primalAut : MulAut (Fin (r+1)→MatrixGL L D.n) :=
  TypeAFramedFixedTransportR10.framedAut (Fin (r+1)) (Fin D.n) L p
    (TypeAProjectiveDualWordR9.successor r).symm (fun _=>k)
    (fun j=>arrowGraph r b D.graph (previous r j))
    (fun j=>arrowPermutation r v D.permutation (previous r j)) H

def dualAut : MulAut (Fin (r+1)→PGL L D.n) :=
  TypeACorrectedWordPointsR9.productAut (Fin (r+1)) (PGL L D.n)
    (TypeAProjectiveDualWordR9.successor r) (fun j=>
      ProjectiveMatrixFrobeniusR7.action (Fin D.n) L
        (arrowPermutation r v D.permutation j).symm (arrowGraph r b D.graph j)
          (iterateFrobeniusEquiv L p k))

theorem bare_eq_right :
    TypeAFramedFixedTransportR10.bareAut (Fin (r+1)) (Fin D.n) L p
      (TypeAProjectiveDualWordR9.successor r).symm (fun _=>k)
      (fun j=>arrowGraph r b D.graph (previous r j))
      (fun j=>arrowPermutation r v D.permutation (previous r j)) =
    rightAut (MatrixGL L D.n) r (TypeAOrderedOldFixedR10.internalGL F L p D k b v)
      (TypeAOrderedOldFixedR10.wrapGL F L p D r k b v) := by
  apply MulEquiv.ext
  intro g
  funext j
  cases j using Fin.cases <;>
    simp [TypeAFramedFixedTransportR10.bareAut,TypeACorrectedWordPointsR9.productAut_apply,
      TypeAProjectiveDualWordR9.successor,arrowGraph,arrowPermutation,rightAut,
      TypeACyclicMatrixReturnR10.right,TypeAOrderedOldFixedR10.internalGL,
      TypeAOrderedOldFixedR10.wrapGL]

theorem dual_eq_left : dualAut F L p D r k b v=
    leftAut (PGL L D.n) r (TypeAOrderedOldFixedR10.internalPGL F L p D k b v)
      (TypeAOrderedOldFixedR10.wrapPGL F L p D r k b v) := by
  apply MulEquiv.ext
  intro g
  funext j
  cases j using Fin.lastCases <;>
    simp [dualAut,TypeACorrectedWordPointsR9.productAut_apply,
      TypeAProjectiveDualWordR9.successor,arrowGraph,arrowPermutation,leftAut,
      TypeACyclicMatrixReturnR10.left,TypeAOrderedOldFixedR10.internalPGL,
      TypeAOrderedOldFixedR10.wrapPGL]

def primalGroup (lower : Bool) : Subgroup (Fin (r+1)→MatrixGL L D.n) :=
  fixedSubgroup (primalAut F L p D r k b v H) ⊓
    Subgroup.pi Set.univ (fun _=>primalCarrier (Fin D.n) L D.weight lower)

def dualGroup (lower : Bool) : Subgroup (Fin (r+1)→PGL L D.n) :=
  fixedSubgroup (dualAut F L p D r k b v) ⊓
    Subgroup.pi Set.univ (fun _=>dualCarrier (Fin D.n) L D.weight lower)

def primalEquiv (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
    (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)
    (lower : Bool) : primalGroup F L p D r k b v H lower≃*rationalGroup F L D lower :=
  (TypeAFramedFixedTransportR10.restrictedEquiv (Fin (r+1)) (Fin D.n) L p
    (TypeAProjectiveDualWordR9.successor r).symm (fun _=>k)
    (fun j=>arrowGraph r b D.graph (previous r j))
    (fun j=>arrowPermutation r v D.permutation (previous r j)) H D.weight hH lower).trans
    ((MulEquiv.subgroupCongr (by rw [bare_eq_right F L p D r k b v])).trans
      (TypeAOrderedOldFixedR10.primalEquiv F L p D r k b v hcard hv lower))

def dualEquiv (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j) (lower : Bool) :
    dualGroup F L p D r k b v lower≃*rationalDual F L D lower :=
  (MulEquiv.subgroupCongr (by unfold dualGroup; rw [dual_eq_left F L p D r k b v])).trans
    (TypeAOrderedOldFixedR10.dualEquiv F L p D r k b v hcard hv lower)

theorem primalEquiv_zero (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
    (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)
    (hzero : H 0=1) (lower : Bool) (x : primalGroup F L p D r k b v H lower) :
    (primalEquiv F L p D r k b v H hcard hv hH lower x).val=x.val 0 := by
  change (H 0)⁻¹*x.val 0*H 0=x.val 0
  rw [hzero]
  simp

@[simp] theorem dualEquiv_zero (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
    (lower : Bool) (x : dualGroup F L p D r k b v lower) :
    (dualEquiv F L p D r k b v hcard hv lower x).val=x.val 0 := rfl

/-- The actual point power returns with SAME old matrix Frobenius. -/
theorem primal_return (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1)
    (g : Fin (r+1)→MatrixGL L D.n) :
    ((primalAut F L p D r k b v H)^(r+1)) g 0=
      matrixFrobenius F L D.n D.permutation D.graph (g 0) := by
  rw [power_apply]
  have hp : (primalAut F L p D r k b v H : (Fin (r+1)→MatrixGL L D.n)→_)=
      TypeAFramePolynomialConjugationR9.polynomial (Fin (r+1)) (Fin D.n) L p
        (fun _=>k) (fun j=>arrowGraph r b D.graph (previous r j))
        (fun j=>arrowPermutation r v D.permutation (previous r j)) (previous r) H L := by
    funext x
    rw [primalAut,TypeAFramedFixedTransportR10.framedAut,TypeACorrectedWordPointsR9.primal_square]
    rfl
  rw [hp,framed_primal_return r L (Fin D.n) p k b D.graph v D.permutation L H hzero]
  unfold matrixFrobenius
  rw [MatrixFrobeniusFiniteFieldR6.qFrobenius_eq_iterate F L p (k*(r+1)) hcard,
    TypeACorrectedWordPointsR9.ambient_polynomial]

/-- The opposite point power returns with the SAME D.projective. -/
theorem dual_return (hcard : Nat.card F=p^(k*(r+1)))
    (g : Fin (r+1)→PGL L D.n) :
    ((dualAut F L p D r k b v)^(r+1)) g 0=D.projective (g 0) := by
  rw [dual_eq_left,power_apply]
  change (TypeACyclicMatrixReturnR10.left r
    (TypeAOrderedOldFixedR10.internalPGL F L p D k b v)
    (TypeAOrderedOldFixedR10.wrapPGL F L p D r k b v))^[r+1] g 0=_
  rw [TypeACyclicMatrixReturnR10.left_return]
  rw [←power_apply]
  change leftReturn (PGL L D.n) r (TypeAOrderedOldFixedR10.internalPGL F L p D k b v)
    (TypeAOrderedOldFixedR10.wrapPGL F L p D r k b v) (g 0)=_
  rw [TypeAOrderedOldFixedR10.dual_return_eq F L p D r k b v hcard]

end Feit.TypeAOrderedFramedOldFixedR10
