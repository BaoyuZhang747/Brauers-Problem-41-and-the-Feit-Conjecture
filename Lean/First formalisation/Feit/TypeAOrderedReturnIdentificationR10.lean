import Feit.TypeAOrderedPairedConstructorR10
import Feit.TypeAOrderedFramedOldFixedR10

/-! WORK ONLY. Concrete ReturnIdentification for the ordered paired datum.
Every return and group equivalence is derived from the same actual framed
and opposite point maps. Native868 has its own bounded constructor release;
this file neither imports nor instantiates a published source proposal. -/
noncomputable section
namespace Feit.TypeAOrderedReturnIdentificationR10
open Matrix
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0<k) (b : Bool) (v : Equiv.Perm (Fin D.n))
  (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
  (H : Fin (r+1)→GeneralLinearGroup (Fin D.n) L)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)

def ordered : PairedCyclicProductToralDomainR9.PairedWordDatum L p r D.n :=
  TypeAOrderedPairedConstructorR10.datum r D.n D.weight v D.permutation hv D.fibers
    F L p D.positive k hk b D.graph H hH

theorem primal_eq : (ordered F L p D r k hk b v hv H hH).raw.primal=
    TypeAOrderedFramedOldFixedR10.primalAut F L p D r k b v H := by
  change TypeANormalizedPairedWordR10.primalPoint L p r D.n k
    (TypeAOrderedFrameReturnR10.arrowGraph r b D.graph)
    (TypeAOrderedFrameReturnR10.arrowPermutation r v D.permutation) H=_
  unfold TypeANormalizedPairedWordR10.primalPoint
    TypeAOrderedFramedOldFixedR10.primalAut TypeAFramedFixedTransportR10.framedAut
  rfl

theorem dual_eq : (ordered F L p D r k hk b v hv H hH).raw.dual=
    TypeAOrderedFramedOldFixedR10.dualAut F L p D r k b v := by
  apply MulEquiv.ext
  intro g
  funext j
  change ProjectiveMatrixFrobeniusR7.automorphismHom (Fin D.n) L
    (TypeACorrectedWordPointsR9.localAut (Fin (r+1)) (Fin D.n) L p (fun _=>k)
      (TypeAOrderedFrameReturnR10.arrowGraph r b D.graph)
      (fun i=>(TypeAOrderedFrameReturnR10.arrowPermutation r v D.permutation i).symm)
      (fun _=>1) j) (g (PairedCyclicProductToralDomainR9.next r j)) =
    ProjectiveMatrixFrobeniusR7.action (Fin D.n) L
      (TypeAOrderedFrameReturnR10.arrowPermutation r v D.permutation j).symm
      (TypeAOrderedFrameReturnR10.arrowGraph r b D.graph j)
      (iterateFrobeniusEquiv L p k) (g (PairedCyclicProductToralDomainR9.next r j))
  have he : TypeACorrectedWordPointsR9.localAut (Fin (r+1)) (Fin D.n) L p (fun _=>k)
      (TypeAOrderedFrameReturnR10.arrowGraph r b D.graph)
      (fun i=>(TypeAOrderedFrameReturnR10.arrowPermutation r v D.permutation i).symm)
      (fun _=>1) j = WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L
      (TypeAOrderedFrameReturnR10.arrowPermutation r v D.permutation j).symm
      (TypeAOrderedFrameReturnR10.arrowGraph r b D.graph j) (iterateFrobeniusEquiv L p k) := by
    apply MulEquiv.ext
    intro x
    simp only [TypeACorrectedWordPointsR9.localAut, MulAut.mul_apply,
      MulAut.conj_apply, one_mul, inv_one, mul_one]
  rw [he]
  rfl

theorem primal_group_eq (lower : Bool) :
    PairedCyclicProductToralDomainR9.rationalGroup L p
      (ordered F L p D r k hk b v hv H hH).raw lower=
    TypeAOrderedFramedOldFixedR10.primalGroup F L p D r k b v H lower := by
  unfold PairedCyclicProductToralDomainR9.rationalGroup
  rw [primal_eq]
  unfold TypeAOrderedFramedOldFixedR10.primalGroup
  congr 1
  ext g
  cases lower with
  | false =>
    change ((∀j, g j∈(GeneralLinearGroup.det : GeneralLinearGroup (Fin D.n) L→*Lˣ).ker) ∧ True) ↔
      (∀j, j∈(Set.univ : Set (Fin (r+1))) →
        g j∈(GeneralLinearGroup.det : GeneralLinearGroup (Fin D.n) L→*Lˣ).ker ∧ True)
    simp only [and_true, Set.mem_univ, forall_const]
  | true =>
    change ((∀j, g j∈(GeneralLinearGroup.det : GeneralLinearGroup (Fin D.n) L→*Lˣ).ker) ∧
        (∀j, g j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)) ↔
      (∀j, j∈(Set.univ : Set (Fin (r+1))) →
        g j∈(GeneralLinearGroup.det : GeneralLinearGroup (Fin D.n) L→*Lˣ).ker ∧
        g j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)
    simp only [Set.mem_univ, forall_const, forall_and]

theorem dual_group_eq (lower : Bool) :
    PairedCyclicProductToralDomainR9.rationalDual L p
      (ordered F L p D r k hk b v hv H hH).raw lower=
    TypeAOrderedFramedOldFixedR10.dualGroup F L p D r k b v lower := by
  unfold PairedCyclicProductToralDomainR9.rationalDual
  rw [dual_eq]
  unfold TypeAOrderedFramedOldFixedR10.dualGroup
  congr 1
  ext g
  cases lower with
  | false =>
    change True ↔ ∀j, j∈(Set.univ : Set (Fin (r+1))) → True
    simp only [implies_true, forall_const]
  | true =>
    change (∀j, g j∈(GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L).map
        ProjGenLinGroup.mk) ↔
      (∀j, j∈(Set.univ : Set (Fin (r+1))) →
        g j∈(GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L).map
          ProjGenLinGroup.mk)
    simp only [Set.mem_univ, forall_const]

/-- The actual old coordinate-zero interface, with every field constructed. -/
def identification (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1) :
    PairedCyclicProductToralDomainR9.ReturnIdentification L p F r D
      (ordered F L p D r k hk b v hv H hH).raw where
  weight_eq := rfl
  primal_return := by
    intro g
    rw [primal_eq]
    exact TypeAOrderedFramedOldFixedR10.primal_return F L p D r k b v H hcard hzero g
  dual_return := by
    intro g
    rw [dual_eq]
    exact TypeAOrderedFramedOldFixedR10.dual_return F L p D r k b v hcard g
  primalEquiv lower :=
    (MulEquiv.subgroupCongr (primal_group_eq F L p D r k hk b v hv H hH lower)).trans
      (TypeAOrderedFramedOldFixedR10.primalEquiv F L p D r k b v H hcard hv hH lower)
  dualEquiv lower :=
    (MulEquiv.subgroupCongr (dual_group_eq F L p D r k hk b v hv H hH lower)).trans
      (TypeAOrderedFramedOldFixedR10.dualEquiv F L p D r k b v hcard hv lower)
  primal_coordinate := by
    intro lower g
    exact TypeAOrderedFramedOldFixedR10.primalEquiv_zero F L p D r k b v H
      hcard hv hH hzero lower
      ((MulEquiv.subgroupCongr (primal_group_eq F L p D r k hk b v hv H hH lower)) g)
  dual_coordinate := by
    intro lower g
    exact TypeAOrderedFramedOldFixedR10.dualEquiv_zero F L p D r k b v hcard hv lower
      ((MulEquiv.subgroupCongr (dual_group_eq F L p D r k hk b v hv H hH lower)) g)

end Feit.TypeAOrderedReturnIdentificationR10
