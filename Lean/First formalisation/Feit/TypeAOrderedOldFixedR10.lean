import Feit.TypeAOrderedFrameReturnR10
import Feit.TypeACyclicMatrixRestrictionsR10
import Feit.MatrixFrobeniusFiniteFieldR6

/-! The ordered cyclic point returns are the SAME old BlockDatum Frobenii.
The field cardinality fixes the total prime exponent. Actual subgroup
restrictions give coordinate-zero MulEquivs to the old rational groups;
no abstract return, finite-group model, or supplied equivalence occurs. -/
noncomputable section
namespace Feit.TypeAOrderedOldFixedR10
open Matrix LangFixedTransporterR3 WeightCentralizerFrobeniusPowerR6
open TypeACyclicFixedEquivR10 TypeACyclicRestrictedEquivR10
open TypeACyclicMatrixRestrictionsR10 TypeAPrimeGraphWrapChartsR9
open ClassicalBlockRationalDLInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (r k : ℕ) (b : Bool) (v : Equiv.Perm (Fin D.n))

def internalGL : MulAut (MatrixGL L D.n) :=
  ambient (Fin D.n) L v b (iterateFrobeniusEquiv L p k)

def wrapGL : MulAut (MatrixGL L D.n) :=
  ambient (Fin D.n) L (D.permutation*(v^r)⁻¹) (wrapGraph (r+1) b D.graph)
    (iterateFrobeniusEquiv L p k)

def internalPGL : MulAut (PGL L D.n) :=
  ProjectiveMatrixFrobeniusR7.action (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k)

def wrapPGL : MulAut (PGL L D.n) :=
  ProjectiveMatrixFrobeniusR7.action (Fin D.n) L (D.permutation*(v^r)⁻¹).symm
    (wrapGraph (r+1) b D.graph) (iterateFrobeniusEquiv L p k)

/-- The full primal return is the literal old matrix Frobenius. -/
theorem primal_return_eq (hcard : Nat.card F=p^(k*(r+1))) :
    rightReturn (MatrixGL L D.n) r (internalGL F L p D k b v) (wrapGL F L p D r k b v)=
      matrixFrobenius F L D.n D.permutation D.graph := by
  apply MulEquiv.ext
  intro g
  change ambient (Fin D.n) L (D.permutation*(v^r)⁻¹) (wrapGraph (r+1) b D.graph)
    (iterateFrobeniusEquiv L p k) (((internalGL F L p D k b v)^r) g)=_
  rw [power_apply]
  have hf : (internalGL F L p D k b v : MatrixGL L D.n→MatrixGL L D.n)=
      TypeATorusForwardConjugationR8.matrixWord L (Fin D.n) p k b v L :=
    funext (TypeACorrectedWordPointsR9.ambient_polynomial (Fin D.n) L p k b v)
  rw [hf,TypeACorrectedWordPointsR9.ambient_polynomial,
    TypeAMatrixWordReturnR9.primal_return]
  unfold matrixFrobenius
  rw [MatrixFrobeniusFiniteFieldR6.qFrobenius_eq_iterate F L p (k*(r+1)) hcard,
    TypeACorrectedWordPointsR9.ambient_polynomial]

/-- The opposite return is the SAME whole-center projective action in D. -/
theorem dual_return_eq (hcard : Nat.card F=p^(k*(r+1))) :
    leftReturn (PGL L D.n) r (internalPGL F L p D k b v) (wrapPGL F L p D r k b v)=D.projective := by
  have hd : D.projective=ProjectiveMatrixFrobeniusR7.action (Fin D.n) L D.permutation.symm
      D.graph (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) :=
    ProjectiveMatrixFrobeniusR7.action_unique (Fin D.n) L D.permutation.symm D.graph
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) D.projective D.projective_square
  rw [hd,MatrixFrobeniusFiniteFieldR6.qFrobenius_eq_iterate F L p (k*(r+1)) hcard]
  apply MulEquiv.ext
  intro g
  change ((internalPGL F L p D k b v)^r) (wrapPGL F L p D r k b v g)=_
  rw [power_apply]
  exact TypeACyclicProjectiveReturnR10.dual_return L (Fin D.n) p k r b D.graph v D.permutation g

theorem primal_return_carrier_eq (hcard : Nat.card F=p^(k*(r+1))) (lower : Bool) :
    fixedSubgroup (rightReturn (MatrixGL L D.n) r
      (internalGL F L p D k b v) (wrapGL F L p D r k b v)) ⊓
        primalCarrier (Fin D.n) L D.weight lower = rationalGroup F L D lower := by
  rw [primal_return_eq F L p D r k b v hcard]
  ext g
  cases lower <;>
    simp [primalCarrier,rationalGroup,primal,and_comm,and_left_comm,and_assoc]

theorem dual_return_carrier_eq (hcard : Nat.card F=p^(k*(r+1))) (lower : Bool) :
    fixedSubgroup (leftReturn (PGL L D.n) r
      (internalPGL F L p D k b v) (wrapPGL F L p D r k b v)) ⊓
        dualCarrier (Fin D.n) L D.weight lower = rationalDual F L D lower := by
  rw [dual_return_eq F L p D r k b v hcard]
  ext g
  cases lower <;> simp [dualCarrier,rationalDual,dual]

def primalEquiv (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j) (lower : Bool) :
    (fixedSubgroup (rightAut (MatrixGL L D.n) r
      (internalGL F L p D k b v) (wrapGL F L p D r k b v)) ⊓
      Subgroup.pi Set.univ (fun _=>primalCarrier (Fin D.n) L D.weight lower) : Subgroup (Fin (r+1)→MatrixGL L D.n))≃*
        rationalGroup F L D lower :=
  (rightRestrictedEquiv (MatrixGL L D.n) (primalCarrier (Fin D.n) L D.weight lower) r
    (internalGL F L p D k b v) (wrapGL F L p D r k b v)
    (fun g hg=>(primal_mem_iff (Fin D.n) L D.weight lower v hv b
      (iterateFrobeniusEquiv L p k) g).mpr hg)).trans
      (MulEquiv.subgroupCongr (primal_return_carrier_eq F L p D r k b v hcard lower))

def dualEquiv (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j) (lower : Bool) :
    (fixedSubgroup (leftAut (PGL L D.n) r
      (internalPGL F L p D k b v) (wrapPGL F L p D r k b v)) ⊓
      Subgroup.pi Set.univ (fun _=>dualCarrier (Fin D.n) L D.weight lower) : Subgroup (Fin (r+1)→PGL L D.n))≃*
        rationalDual F L D lower := by
  have hi : ∀i j,D.weight (v.symm i)=D.weight (v.symm j)↔D.weight i=D.weight j := by
    intro i j
    simpa only [Equiv.apply_symm_apply] using (hv (v.symm i) (v.symm j)).symm
  exact (leftRestrictedEquiv (PGL L D.n) (dualCarrier (Fin D.n) L D.weight lower) r
    (internalPGL F L p D k b v) (wrapPGL F L p D r k b v)
    (fun g hg=>dual_inverse_mem (Fin D.n) L D.weight lower v.symm hi b
      (iterateFrobeniusEquiv L p k) g hg)).trans
        (MulEquiv.subgroupCongr (dual_return_carrier_eq F L p D r k b v hcard lower))

@[simp] theorem primalEquiv_zero (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j) (lower : Bool)
    (x : (fixedSubgroup (rightAut (MatrixGL L D.n) r
      (internalGL F L p D k b v) (wrapGL F L p D r k b v)) ⊓
      Subgroup.pi Set.univ (fun _=>primalCarrier (Fin D.n) L D.weight lower) : Subgroup (Fin (r+1)→MatrixGL L D.n))) :
    (primalEquiv F L p D r k b v hcard hv lower x).val=x.val 0 := rfl

@[simp] theorem dualEquiv_zero (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j) (lower : Bool)
    (x : (fixedSubgroup (leftAut (PGL L D.n) r
      (internalPGL F L p D k b v) (wrapPGL F L p D r k b v)) ⊓
      Subgroup.pi Set.univ (fun _=>dualCarrier (Fin D.n) L D.weight lower) : Subgroup (Fin (r+1)→PGL L D.n))) :
    (dualEquiv F L p D r k b v hcard hv lower x).val=x.val 0 := rfl

end Feit.TypeAOrderedOldFixedR10
