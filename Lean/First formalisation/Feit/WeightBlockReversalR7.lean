import Feit.WeightFiberPermutationR6
import Feit.PermutationOrbitReflectionR7

/-! A literal block-preserving reversal of an index permutation. All point
cycles above the same weight cycle are anchored over the SAME chosen weight.
Reflection therefore respects the equality-of-weight relation, including
nontrivial return permutations inside a block. No prescribed reversal or
identity-holonomy premise is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.WeightBlockReversalR7
open WeightedZeroGradeBlocksR3 (Weight)
open WeightFiberPermutationR6 PermutationOrbitReflectionR7

variable (I : Type*) (w : I → ℤ) (e : Equiv.Perm I)
  (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)

def weightPoint (x : I) : Weight w := ⟨w x,⟨x,rfl⟩⟩

theorem weightPoint_step (x : I) :
    weightPoint I w (e x)=weightPermutation I w e he (weightPoint I w x) := by
  apply Subtype.ext
  exact (weightPermutation_value I w e he (weightPoint I w x) ⟨x,rfl⟩).symm

theorem weightPoint_inverse (x : I) :
    weightPoint I w (e.symm x)=(weightPermutation I w e he).symm (weightPoint I w x) := by
  apply (weightPermutation I w e he).injective
  rw [Equiv.apply_symm_apply,← weightPoint_step,Equiv.apply_symm_apply]

theorem weightPoint_zpow (x : I) (z : ℤ) :
    weightPoint I w ((e^z) x)=((weightPermutation I w e he)^z) (weightPoint I w x) := by
  induction z using Int.induction_on with
  | zero => rfl
  | succ z ih =>
    rw [add_comm (z:ℤ) 1,zpow_add,zpow_one,Equiv.Perm.mul_apply,
      weightPoint_step,ih,zpow_add,zpow_one,Equiv.Perm.mul_apply]
  | pred z ih =>
    rw [sub_eq_add_neg,add_comm (-(z:ℤ)) (-1),zpow_add,zpow_neg_one,Equiv.Perm.mul_apply]
    change weightPoint I w (e.symm _)=_
    rw [weightPoint_inverse I w e he,ih,zpow_add,zpow_neg_one,Equiv.Perm.mul_apply]
    rfl

def orbitMap : Orbits e → Orbits (weightPermutation I w e he) :=
  Quotient.map (weightPoint I w) (by
    intro x y h
    obtain ⟨z,rfl⟩ := h
    exact ⟨z,(weightPoint_zpow I w e he x z).symm⟩)

def baseWeight (o : Orbits e) : Weight w := Quotient.out (orbitMap I w e he o)

theorem exists_aligned_anchor (o : Orbits e) :
    ∃ x : I, (Quotient.mk _ x : Orbits e)=o ∧ weightPoint I w x=baseWeight I w e he o := by
  let x := Quotient.out o
  have hx : (Quotient.mk _ x : Orbits e)=o := Quotient.out_eq o
  have hm : (Quotient.mk _ (weightPoint I w x) : Orbits (weightPermutation I w e he))=
      orbitMap I w e he o := congrArg (orbitMap I w e he) hx
  have hb : (Quotient.mk _ (baseWeight I w e he o) : Orbits (weightPermutation I w e he))=
      orbitMap I w e he o := Quotient.out_eq _
  obtain ⟨z,hz⟩ := Quotient.exact (hm.trans hb.symm)
  refine ⟨(e^z) x,?_,(weightPoint_zpow I w e he x z).trans hz⟩
  exact (Quotient.sound (show e.SameCycle x ((e^z) x) from ⟨z,rfl⟩)).symm.trans hx

def alignedAnchor (o : Orbits e) : I := Classical.choose (exists_aligned_anchor I w e he o)

theorem alignedAnchor_orbit (o : Orbits e) :
    (Quotient.mk _ (alignedAnchor I w e he o) : Orbits e)=o :=
  (Classical.choose_spec (exists_aligned_anchor I w e he o)).1

theorem alignedAnchor_weight (o : Orbits e) :
    weightPoint I w (alignedAnchor I w e he o)=baseWeight I w e he o :=
  (Classical.choose_spec (exists_aligned_anchor I w e he o)).2

def reversal : Equiv.Perm I :=
  reflection e (alignedAnchor I w e he) (alignedAnchor_orbit I w e he)

theorem reversal_involutive : Function.Involutive (reversal I w e he) :=
  reflection_involutive e (alignedAnchor I w e he) (alignedAnchor_orbit I w e he)

theorem reversal_conjugates : reversal I w e he * e * (reversal I w e he)⁻¹=e⁻¹ :=
  reflection_conjugates e (alignedAnchor I w e he) (alignedAnchor_orbit I w e he)

theorem reversal_preserves (x y : I) (hxy : w x=w y) :
    w (reversal I w e he x)=w (reversal I w e he y) := by
  let a := alignedAnchor I w e he
  let ha := alignedAnchor_orbit I w e he
  let u := exponent e a ha x
  let v := exponent e a ha y
  have hp : weightPoint I w x=weightPoint I w y := Subtype.ext hxy
  have hb : baseWeight I w e he (Quotient.mk _ x)=baseWeight I w e he (Quotient.mk _ y) :=
    congrArg Quotient.out (congrArg (Quotient.mk (Equiv.Perm.SameCycle.setoid (weightPermutation I w e he))) hp)
  have hu : ((weightPermutation I w e he)^u) (baseWeight I w e he (Quotient.mk _ x))=weightPoint I w x := by
    rw [← alignedAnchor_weight I w e he]
    exact (weightPoint_zpow I w e he _ u).symm.trans
      (congrArg (weightPoint I w) (exponent_spec e a ha x))
  have hv : ((weightPermutation I w e he)^v) (baseWeight I w e he (Quotient.mk _ x))=weightPoint I w y := by
    rw [hb,← alignedAnchor_weight I w e he]
    exact (weightPoint_zpow I w e he _ v).symm.trans
      (congrArg (weightPoint I w) (exponent_spec e a ha y))
  have hn := inverse_powers_eq (weightPermutation I w e he)
    (baseWeight I w e he (Quotient.mk _ x)) u v (hu.trans (hp.trans hv.symm))
  have hrx : weightPoint I w (reversal I w e he x)=
      ((weightPermutation I w e he)^(-u)) (baseWeight I w e he (Quotient.mk _ x)) :=
    (weightPoint_zpow I w e he _ (-u)).trans
      (congrArg ((weightPermutation I w e he)^(-u)) (alignedAnchor_weight I w e he _))
  have hry : weightPoint I w (reversal I w e he y)=
      ((weightPermutation I w e he)^(-v)) (baseWeight I w e he (Quotient.mk _ y)) :=
    (weightPoint_zpow I w e he _ (-v)).trans
      (congrArg ((weightPermutation I w e he)^(-v)) (alignedAnchor_weight I w e he _))
  exact congrArg (fun b : Weight w => b.val)
    (hrx.trans (hn.trans ((congrArg ((weightPermutation I w e he)^(-v)) hb).trans hry.symm)))

theorem reversal_fibers (x y : I) :
    w (reversal I w e he x)=w (reversal I w e he y) ↔ w x=w y := by
  constructor
  · intro h
    have hh := reversal_preserves I w e he _ _ h
    rw [reversal_involutive I w e he x,reversal_involutive I w e he y] at hh
    exact hh
  · exact reversal_preserves I w e he x y

include he in
theorem exists_block_reversal : ∃ r : Equiv.Perm I,
    Function.Involutive r ∧ r*e*r⁻¹=e⁻¹ ∧ (∀ i j,w (r i)=w (r j) ↔ w i=w j) :=
  ⟨reversal I w e he,reversal_involutive I w e he,reversal_conjugates I w e he,
    reversal_fibers I w e he⟩

end Feit.WeightBlockReversalR7
