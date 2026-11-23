import Feit.TypeAOrderedTorusZeroR10
import Feit.TypeANativeTorusMembershipR10
import Feit.TypeAOrderedReturnIdentificationR10

/-! Every torus of the actual ordered product has its two rational torus
groups identified with the SAME coordinate-zero old torus pair. The
restrictions are derived from actual fixed-point membership, and both
maps retain the original zero-coordinate matrix/projective element. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedTorusZeroEquivR10
open Matrix PairedCyclicProductToralDomainR9
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0<k) (b : Bool) (v : Equiv.Perm (Fin D.n))
  (hv : ∀i j,D.weight (v i)=D.weight (v j)↔D.weight i=D.weight j)
  (H : Index r→GeneralLinearGroup (Fin D.n) L)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L)
  (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1) (lower : Bool)
  (T : TorusPair L p (TypeAOrderedReturnIdentificationR10.ordered
    F L p D r k hk b v hv H hH).raw lower)

local notation "W" => PairedCyclicProductToralDomainR9.PairedWordDatum.raw (TypeAOrderedReturnIdentificationR10.ordered
  F L p D r k hk b v hv H hH)
local notation "R" => TypeAOrderedReturnIdentificationR10.identification
  F L p D r k hk b v hv H hH hcard hzero
local notation "T0" => TypeAOrderedTorusZeroR10.torusPair
  F L p D r k hk b v hv H hH lower T hcard hzero

theorem primal_mem (x : rationalGroup L p W lower) :
    x∈torusPoints L p W lower T↔
      (ReturnIdentification.primalEquiv R) lower x∈ClassicalBlockRationalDLInterfaceR7.torusPoints F L D lower T0 := by
  change x∈torusPoints L p W lower T↔
    ((ReturnIdentification.primalEquiv R) lower x).val∈ClassicalBlockRationalDLInterfaceR7.torusConjugate
      L D.n (T.primalConjugator 0)
  rw [(ReturnIdentification.primal_coordinate R)]
  exact TypeANativeTorusMembershipR10.torus_mem L p W lower T x

theorem dual_mem (x : rationalDual L p W lower) :
    x∈dualTorusPoints L p W lower T↔
      (ReturnIdentification.dualEquiv R) lower x∈ClassicalBlockRationalDLInterfaceR7.dualTorusPoints F L D lower T0 := by
  change x∈dualTorusPoints L p W lower T↔
    ((ReturnIdentification.dualEquiv R) lower x).val∈(ClassicalBlockRationalDLInterfaceR7.torusConjugate
      L D.n (T.dualConjugator 0)).map ProjGenLinGroup.mk
  rw [(ReturnIdentification.dual_coordinate R)]
  exact TypeANativeTorusMembershipR10.dual_torus_mem L p W lower T x

def primalEquiv : torusPoints L p W lower T≃*
    ClassicalBlockRationalDLInterfaceR7.torusPoints F L D lower T0 :=
  (((ReturnIdentification.primalEquiv R) lower).subgroupMap (torusPoints L p W lower T)).trans
    (MulEquiv.subgroupCongr (by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (primal_mem F L p D r k hk b v hv H hH hcard hzero lower T x).mp hx
      · intro hy
        refine ⟨((ReturnIdentification.primalEquiv R) lower).symm y,?_,((ReturnIdentification.primalEquiv R) lower).apply_symm_apply y⟩
        apply (primal_mem F L p D r k hk b v hv H hH hcard hzero lower T _).mpr
        simpa only [MulEquiv.apply_symm_apply] using hy))

def dualEquiv : dualTorusPoints L p W lower T≃*
    ClassicalBlockRationalDLInterfaceR7.dualTorusPoints F L D lower T0 :=
  (((ReturnIdentification.dualEquiv R) lower).subgroupMap (dualTorusPoints L p W lower T)).trans
    (MulEquiv.subgroupCongr (by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (dual_mem F L p D r k hk b v hv H hH hcard hzero lower T x).mp hx
      · intro hy
        refine ⟨((ReturnIdentification.dualEquiv R) lower).symm y,?_,((ReturnIdentification.dualEquiv R) lower).apply_symm_apply y⟩
        apply (dual_mem F L p D r k hk b v hv H hH hcard hzero lower T _).mpr
        simpa only [MulEquiv.apply_symm_apply] using hy))

theorem primalEquiv_zero (x : torusPoints L p W lower T) :
    (primalEquiv F L p D r k hk b v hv H hH hcard hzero lower T x).val.val=x.val.val 0 := by
  change ((ReturnIdentification.primalEquiv R) lower x.val).val=x.val.val 0
  exact (ReturnIdentification.primal_coordinate R) lower x.val

theorem dualEquiv_zero (x : dualTorusPoints L p W lower T) :
    (dualEquiv F L p D r k hk b v hv H hH hcard hzero lower T x).val.val=x.val.val 0 := by
  change ((ReturnIdentification.dualEquiv R) lower x.val).val=x.val.val 0
  exact (ReturnIdentification.dual_coordinate R) lower x.val

end Feit.TypeAOrderedTorusZeroEquivR10
