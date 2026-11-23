import Feit.TypeAOldTorusPairedLiftR10
import Feit.TypeAOrderedReturnIdentificationR10
import Feit.TypeAOrderedTorusReturnR10

/-! Every supplied old torus pair lifts to the actual ordered native datum,
and the constructed rational-group return maps restrict to its actual torus
subgroups. This is a forward construction, with no arbitrary-pair converse,
toral-character, source-applicability or series premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldTorusReturnLiftR10
open Matrix ClassicalBlockRationalDLInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (r k : ℕ) (hk : 0<k) (b : Bool)
  (v : Equiv.Perm (Fin D.n))
  (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
  (H : Fin (r+1)→MatrixGL L D.n)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)
  (hcard : Nat.card F=p^(k*(r+1)))
local notation "PP" => TypeAOrderedReturnIdentificationR10.ordered F L p D r k hk b v hv H hH

def liftedPair (lower : Bool) (T : TorusPair F L D lower) :
    PairedCyclicProductToralDomainR9.TorusPair L p (PP).raw lower :=
  TypeAOldTorusPairedLiftR10.torusPair F L p D r k hk b v hcard H hv hH
    (PP).raw (by rfl) lower T

variable (hzero : H 0=1)
local notation "RR" => TypeAOrderedReturnIdentificationR10.identification
  F L p D r k hk b v hv H hH hcard hzero

theorem primal_mem_iff (lower : Bool) (T : TorusPair F L D lower)
    (x : PairedCyclicProductToralDomainR9.rationalGroup L p (PP).raw lower) :
    x∈PairedCyclicProductToralDomainR9.torusPoints L p (PP).raw lower
      (liftedPair F L p D r k hk b v hv H hH hcard lower T) ↔
    (RR).primalEquiv lower x∈torusPoints F L D lower T := by
  let y := MulEquiv.subgroupCongr
    (TypeAOrderedReturnIdentificationR10.primal_group_eq F L p D r k hk b v hv H hH lower) x
  have hy : (TypeAOrderedFramedOldFixedR10.primalGroup F L p D r k b v H lower).subtype y=x.val := rfl
  have hh := TypeAOrderedTorusReturnR10.primal_mem_iff F L p D r k b v H
    hcard hv hH lower T.primalConjugator y
  change (∀i : Fin (r+1),x.val i∈torusConjugate L D.n
    (H i*TypeAOldTorusFramesR10.forward (Fin D.n) L v b
      (iterateFrobeniusEquiv L p k) T.primalConjugator i.val)) ↔
      (TypeAOrderedFramedOldFixedR10.primalEquiv F L p D r k b v H
        hcard hv hH lower y).val∈torusConjugate L D.n T.primalConjugator
  simpa only [TypeAOrderedTorusReturnR10.primalTorus,Subgroup.mem_comap,
    Subgroup.mem_pi,Set.mem_univ,forall_const,TypeAOrderedOldFixedR10.internalGL,
    TypeAOldTorusFramesR10.forward,TypeACyclicFixedEquivR10.power_apply,hy] using hh

theorem dual_mem_iff (lower : Bool) (T : TorusPair F L D lower)
    (x : PairedCyclicProductToralDomainR9.rationalDual L p (PP).raw lower) :
    x∈PairedCyclicProductToralDomainR9.dualTorusPoints L p (PP).raw lower
      (liftedPair F L p D r k hk b v hv H hH hcard lower T) ↔
    (RR).dualEquiv lower x∈dualTorusPoints F L D lower T := by
  let y := MulEquiv.subgroupCongr
    (TypeAOrderedReturnIdentificationR10.dual_group_eq F L p D r k hk b v hv H hH lower) x
  have hy : (TypeAOrderedFramedOldFixedR10.dualGroup F L p D r k b v lower).subtype y=x.val := rfl
  have hh := TypeAOrderedTorusReturnR10.dual_mem_iff F L p D r k b v
    hcard hv lower T.dualConjugator y
  have hb (i : ℕ) : TypeAOldTorusFramesR10.backward (Fin D.n) L v b
      (iterateFrobeniusEquiv L p k) T.dualConjugator i=
      ((WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L v.symm b
        (iterateFrobeniusEquiv L p k))^i).symm T.dualConjugator := by
    unfold TypeAOldTorusFramesR10.backward
    rw [←TypeACyclicFixedEquivR10.power_apply]
    change (((WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L v.symm b
      (iterateFrobeniusEquiv L p k))⁻¹)^i) T.dualConjugator=_
    rw [inv_pow,MulAut.inv_def]
  change (∀i : Fin (r+1),x.val i∈(torusConjugate L D.n
    (TypeAOldTorusFramesR10.backward (Fin D.n) L v b
      (iterateFrobeniusEquiv L p k) T.dualConjugator i.val)).map ProjGenLinGroup.mk) ↔
      (TypeAOrderedFramedOldFixedR10.dualEquiv F L p D r k b v hcard hv lower y).val∈
        (torusConjugate L D.n T.dualConjugator).map ProjGenLinGroup.mk
  simp_rw [hb]
  simpa only [TypeAOrderedTorusReturnR10.dualTorus,Subgroup.mem_comap,
    Subgroup.mem_pi,Set.mem_univ,forall_const,hy] using hh

def primalTorusEquiv (lower : Bool) (T : TorusPair F L D lower) :
    PairedCyclicProductToralDomainR9.torusPoints L p (PP).raw lower
      (liftedPair F L p D r k hk b v hv H hH hcard lower T) ≃*
    torusPoints F L D lower T :=
  ((RR).primalEquiv lower).subgroupMap _ |>.trans (MulEquiv.subgroupCongr (by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (primal_mem_iff F L p D r k hk b v hv H hH hcard hzero lower T x).mp hx
    · intro hy
      refine ⟨((RR).primalEquiv lower).symm y,?_,MulEquiv.apply_symm_apply _ y⟩
      apply (primal_mem_iff F L p D r k hk b v hv H hH hcard hzero lower T _).mpr
      simpa only [MulEquiv.apply_symm_apply] using hy))

def dualTorusEquiv (lower : Bool) (T : TorusPair F L D lower) :
    PairedCyclicProductToralDomainR9.dualTorusPoints L p (PP).raw lower
      (liftedPair F L p D r k hk b v hv H hH hcard lower T) ≃*
    dualTorusPoints F L D lower T :=
  ((RR).dualEquiv lower).subgroupMap _ |>.trans (MulEquiv.subgroupCongr (by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (dual_mem_iff F L p D r k hk b v hv H hH hcard hzero lower T x).mp hx
    · intro hy
      refine ⟨((RR).dualEquiv lower).symm y,?_,MulEquiv.apply_symm_apply _ y⟩
      apply (dual_mem_iff F L p D r k hk b v hv H hH hcard hzero lower T _).mpr
      simpa only [MulEquiv.apply_symm_apply] using hy))

@[simp] theorem primalTorusEquiv_value (lower : Bool) (T : TorusPair F L D lower)
    (x : PairedCyclicProductToralDomainR9.torusPoints L p (PP).raw lower
      (liftedPair F L p D r k hk b v hv H hH hcard lower T)) :
    (primalTorusEquiv F L p D r k hk b v hv H hH hcard hzero lower T x).val=
      (RR).primalEquiv lower x.val := rfl

@[simp] theorem dualTorusEquiv_value (lower : Bool) (T : TorusPair F L D lower)
    (x : PairedCyclicProductToralDomainR9.dualTorusPoints L p (PP).raw lower
      (liftedPair F L p D r k hk b v hv H hH hcard lower T)) :
    (dualTorusEquiv F L p D r k hk b v hv H hH hcard hzero lower T x).val=
      (RR).dualEquiv lower x.val := rfl

end Feit.TypeAOldTorusReturnLiftR10
