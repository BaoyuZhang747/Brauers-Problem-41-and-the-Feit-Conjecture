import Feit.TypeAOrderedFramedOldFixedR10
import Feit.TypeAOldTorusFixedMembershipR10

/-! The actual ordered return equivalences restrict to the forward torus
families. The membership comparison is derived from fixed coordinates and
the SAME conjugators, without a torus-matching premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedTorusReturnR10
open Matrix LangFixedTransporterR3 ClassicalBlockRationalDLInterfaceR7
open TypeAOrderedFramedOldFixedR10 TypeACyclicFixedEquivR10
open TypeAOldTorusFixedMembershipR10 TypeACyclicMatrixRestrictionsR10
open TypeAOrderedFrameReturnR10
open CycleFactorReversalR9 (previous)
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (r k : ℕ) (b : Bool) (v : Equiv.Perm (Fin D.n))
  (H : Fin (r+1)→MatrixGL L D.n)

def primalTorus (lower : Bool) (C : MatrixGL L D.n) :
    Subgroup (primalGroup F L p D r k b v H lower) :=
  (Subgroup.pi Set.univ (fun i : Fin (r+1)=>torusConjugate L D.n
    (H i*((TypeAOrderedOldFixedR10.internalGL F L p D k b v)^i.val) C))).comap
      (primalGroup F L p D r k b v H lower).subtype

def dualTorus (lower : Bool) (C : MatrixGL L D.n) :
    Subgroup (dualGroup F L p D r k b v lower) :=
  (Subgroup.pi Set.univ (fun i : Fin (r+1)=>(torusConjugate L D.n
    (((WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L v.symm b
      (iterateFrobeniusEquiv L p k))^i.val).symm C)).map ProjGenLinGroup.mk)).comap
        (dualGroup F L p D r k b v lower).subtype

variable (hcard : Nat.card F=p^(k*(r+1)))
  (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)

theorem primal_mem_iff (lower : Bool) (C : MatrixGL L D.n)
    (x : primalGroup F L p D r k b v H lower) :
    x∈primalTorus F L p D r k b v H lower C ↔
      (primalEquiv F L p D r k b v H hcard hv hH lower x).val∈torusConjugate L D.n C := by
  let y := TypeAFramedFixedTransportR10.restrictedEquiv (Fin (r+1)) (Fin D.n) L p
    (TypeAProjectiveDualWordR9.successor r).symm (fun _=>k)
    (fun j=>arrowGraph r b D.graph (previous r j))
    (fun j=>arrowPermutation r v D.permutation (previous r j)) H D.weight hH lower x
  have hy : y.val∈fixedSubgroup (rightAut (MatrixGL L D.n) r
      (TypeAOrderedOldFixedR10.internalGL F L p D k b v)
      (TypeAOrderedOldFixedR10.wrapGL F L p D r k b v)) := by
    rw [←bare_eq_right F L p D r k b v]
    exact y.property.1
  have hh := right_all_torus_mem L D.n r v b (iterateFrobeniusEquiv L p k)
    (TypeAOrderedOldFixedR10.wrapGL F L p D r k b v) C ⟨y.val,hy⟩
  change (∀i : Fin (r+1), (H i)⁻¹*x.val i*H i∈torusConjugate L D.n
    (((TypeAOrderedOldFixedR10.internalGL F L p D k b v)^i.val) C)) ↔
      (H 0)⁻¹*x.val 0*H 0∈torusConjugate L D.n C at hh
  change (∀i : Fin (r+1), i∈Set.univ → x.val i∈torusConjugate L D.n
    (H i*((TypeAOrderedOldFixedR10.internalGL F L p D k b v)^i.val) C)) ↔
      (H 0)⁻¹*x.val 0*H 0∈torusConjugate L D.n C
  simpa only [Set.mem_univ,forall_const,frame_torus_mem] using hh

theorem dual_mem_iff (lower : Bool) (C : MatrixGL L D.n)
    (x : dualGroup F L p D r k b v lower) :
    x∈dualTorus F L p D r k b v lower C ↔
      (dualEquiv F L p D r k b v hcard hv lower x).val∈
        (torusConjugate L D.n C).map ProjGenLinGroup.mk := by
  have hx : x.val∈fixedSubgroup (leftAut (PGL L D.n) r
      (TypeAOrderedOldFixedR10.internalPGL F L p D k b v)
      (TypeAOrderedOldFixedR10.wrapPGL F L p D r k b v)) := by
    rw [←dual_eq_left F L p D r k b v]
    exact x.property.1
  have hh := left_all_torus_mem L D.n r v.symm b (iterateFrobeniusEquiv L p k)
    (TypeAOrderedOldFixedR10.wrapPGL F L p D r k b v) C ⟨x.val,hx⟩
  change (∀i : Fin (r+1), i∈Set.univ → x.val i∈
    (torusConjugate L D.n (((WeightCentralizerFrobeniusPowerR6.ambient
      (Fin D.n) L v.symm b (iterateFrobeniusEquiv L p k))^i.val).symm C)).map
        ProjGenLinGroup.mk) ↔ x.val 0∈(torusConjugate L D.n C).map ProjGenLinGroup.mk
  simpa only [Set.mem_univ,forall_const] using hh

private def restrictEquiv {G K : Type} [Group G] [Group K]
    (e : G≃*K) (S : Subgroup G) (T : Subgroup K)
    (h : ∀x,x∈S↔e x∈T) : S≃*T :=
  (e.subgroupMap S).trans (MulEquiv.subgroupCongr (by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (h x).mp hx
    · intro hy
      refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
      exact (h (e.symm y)).mpr (by
        simpa only [MulEquiv.apply_symm_apply] using hy)))

def primalTorusEquiv (lower : Bool) (C : MatrixGL L D.n) :
    primalTorus F L p D r k b v H lower C ≃*
      (torusConjugate L D.n C).comap (rationalGroup F L D lower).subtype :=
  restrictEquiv (primalEquiv F L p D r k b v H hcard hv hH lower)
    (primalTorus F L p D r k b v H lower C) _
    (primal_mem_iff F L p D r k b v H hcard hv hH lower C)

def dualTorusEquiv (lower : Bool) (C : MatrixGL L D.n) :
    dualTorus F L p D r k b v lower C ≃*
      ((torusConjugate L D.n C).map ProjGenLinGroup.mk).comap
        (rationalDual F L D lower).subtype :=
  restrictEquiv (dualEquiv F L p D r k b v hcard hv lower)
    (dualTorus F L p D r k b v lower C) _
    (dual_mem_iff F L p D r k b v hcard hv lower C)

@[simp] theorem primalTorusEquiv_value (lower : Bool) (C : MatrixGL L D.n)
    (x : primalTorus F L p D r k b v H lower C) :
    (primalTorusEquiv F L p D r k b v H hcard hv hH lower C x).val=
      primalEquiv F L p D r k b v H hcard hv hH lower x.val := rfl

@[simp] theorem dualTorusEquiv_value (lower : Bool) (C : MatrixGL L D.n)
    (x : dualTorus F L p D r k b v lower C) :
    (dualTorusEquiv F L p D r k b v hcard hv lower C x).val=
      dualEquiv F L p D r k b v hcard hv lower x.val := rfl

end Feit.TypeAOrderedTorusReturnR10
