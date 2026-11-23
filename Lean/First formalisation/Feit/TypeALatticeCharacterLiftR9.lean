import Feit.TypeALatticeNumeratorRelationR9
import Feit.TypeALatticeProjectivePointsR8
import Feit.BoundedCharacterSourceLiftR9

/-! Every character of the actual native difference cokernel lifts to
an L-unit character fixed by the actual signed integral Frobenius.
The positive prime-to-p annihilator is derived from the signed numerator. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALatticeCharacterLiftR9
open TypeADiagonalLatticesR8 TypeALatticeProjectivePointsR8 TypeALatticeNumeratorRelationR9
variable (I : Type*) [Fintype I] [DecidableEq I] (e : Equiv.Perm I)
  (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "f" => TypeADiagonalPeriodR8.characterEnd I e q
local notation "h" => Int.natAbs (q^(orderOf e)-1)

theorem cokernel_nsmul_zero (x : Cokernel I e p k b) : h • x=0 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (f-1).range x
  rw [←map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨positiveNumerator I e p k b a,?_⟩
  simpa only [natCast_zsmul] using difference_positiveNumerator I e p k b a

theorem cokernel_pow_one (x : Multiplicative (Cokernel I e p k b)) : x^h=1 := by
  apply Multiplicative.toAdd.injective
  exact cokernel_nsmul_zero I e p k b x.toAdd

variable (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)
  (chi : Multiplicative (Cokernel I e p k b)→*ℂˣ)

def sourceLift : Multiplicative (Cokernel I e p k b)→*Lˣ :=
  BoundedCharacterSourceLiftR9.lift (Multiplicative (Cokernel I e p k b)) L p psi h
    (Int.natAbs_pos.mpr (SignedPrimeTorusDenominatorR8.denominator_ne_zero
      p k (orderOf e) hk (orderOf_pos e) b))
    (TypeARationalDiagonalR8.denominator_coprime I e p k hk b)
    (cokernel_pow_one I e p k b) chi

def latticeLift : Character I→+Additive Lˣ :=
  (sourceLift I e p k hk b L psi chi).toAdditiveRight.comp (QuotientAddGroup.mk' (f-1).range)

theorem latticeLift_value (x : Character I) :
    (psi (Additive.toMul (latticeLift I e p k hk b L psi chi x))).val=
      chi (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x)) :=
  BoundedCharacterSourceLiftR9.psi_lift (Multiplicative (Cokernel I e p k b)) L p psi h _ _ _ chi _

theorem latticeLift_fixed :
    (latticeLift I e p k hk b L psi chi).comp f=latticeLift I e p k hk b L psi chi := by
  apply AddMonoidHom.ext
  intro x
  have hm : QuotientAddGroup.mk' (f-1).range (f x)=QuotientAddGroup.mk' (f-1).range x := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨x,rfl⟩
  change (sourceLift I e p k hk b L psi chi).toAdditiveRight
      (QuotientAddGroup.mk' (f-1).range (f x))=_
  rw [hm]
  rfl

end Feit.TypeALatticeCharacterLiftR9
