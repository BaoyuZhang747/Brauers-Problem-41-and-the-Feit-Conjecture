import Feit.WeightFiberCycleR6
import Feit.PermutationOrbitReflectionR7

/-! A commuting original index permutation transports the literal return
permutation between actual weight fibres. Reflecting that return permutation
then gives an explicit anti-equivariant fibre equivalence. No return map is
assumed to be the identity; this is the local ingredient for a simultaneous
block reflection lifted to the original multiplicity index. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.WeightFiberReturnReversalR7
open WeightedZeroGradeBlocksR3 (Weight Fiber)
open WeightFiberPermutationR6 WeightFiberCycleR6 PermutationOrbitReflectionR7

variable (I : Type*) (w : I → ℤ) (e u : Equiv.Perm I)
  (he : ∀i j,w (e i)=w (e j) ↔ w i=w j)
  (hu : ∀i j,w (u i)=w (u j) ↔ w i=w j)
  (hcomm : Commute u e) (a b : Weight w)
  (hab : weightPermutation I w u hu a=b) (r : ℕ)
  (ha : ((weightPermutation I w e he)^r) a=a)
  (hb : ((weightPermutation I w e he)^r) b=b)

include hcomm in
theorem transport_return (x : Fiber w a) :
    fiberEquiv I w u hu a b hab (returnPermutation I w e he a r ha x)=
      returnPermutation I w e he b r hb (fiberEquiv I w u hu a b hab x) := by
  apply Subtype.ext
  change u ((e^r) x.val)=(e^r) (u x.val)
  exact congrArg (fun v : Equiv.Perm I => v x.val) (hcomm.pow_right r).eq

def returnReflection : Equiv.Perm (Fiber w a) :=
  reflection (returnPermutation I w e he a r ha)
    Quotient.out Quotient.out_eq

theorem returnReflection_involutive : Function.Involutive (returnReflection I w e he a r ha) :=
  reflection_involutive _ _ _

def antiReturnEquiv : Fiber w a ≃ Fiber w b :=
  (returnReflection I w e he a r ha).trans (fiberEquiv I w u hu a b hab)

include hcomm in
theorem antiReturnEquiv_step (x : Fiber w a) :
    antiReturnEquiv I w e u he hu a b hab r ha (returnPermutation I w e he a r ha x)=
      (returnPermutation I w e he b r hb).symm
        (antiReturnEquiv I w e u he hu a b hab r ha x) := by
  apply (returnPermutation I w e he b r hb).injective
  rw [Equiv.apply_symm_apply]
  change returnPermutation I w e he b r hb
      (fiberEquiv I w u hu a b hab
        (returnReflection I w e he a r ha (returnPermutation I w e he a r ha x)))=
    fiberEquiv I w u hu a b hab (returnReflection I w e he a r ha x)
  rw [←transport_return I w e u he hu hcomm a b hab r ha hb]
  apply congrArg (fiberEquiv I w u hu a b hab)
  have hh := reflection_zpow (returnPermutation I w e he a r ha)
    Quotient.out Quotient.out_eq x 1
  change returnPermutation I w e he a r ha
    (returnReflection I w e he a r ha (returnPermutation I w e he a r ha x))=
    returnReflection I w e he a r ha x
  have hstep : returnReflection I w e he a r ha (returnPermutation I w e he a r ha x)=
      (returnPermutation I w e he a r ha).symm (returnReflection I w e he a r ha x) := by
    simpa only [zpow_one,zpow_neg_one,Equiv.Perm.inv_def,returnReflection] using hh
  rw [hstep,Equiv.apply_symm_apply]

include hcomm hb in
theorem antiReturnEquiv_value_step (x : Fiber w a) :
    (antiReturnEquiv I w e u he hu a b hab r ha
      (returnPermutation I w e he a r ha x)).val=
      (e^r).symm (antiReturnEquiv I w e u he hu a b hab r ha x).val :=
  congrArg Subtype.val (antiReturnEquiv_step I w e u he hu hcomm a b hab r ha hb x)

end Feit.WeightFiberReturnReversalR7
