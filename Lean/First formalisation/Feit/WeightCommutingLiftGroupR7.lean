import Feit.WeightFiberPermutationR6
import Feit.AbelianOrbitReflectionR7
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The actual group of equality-weight preserving index permutations
commuting with e, and its literal action on the weight range. Every element
of the image retains an original commuting index lift. -/
noncomputable section
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
namespace Feit.WeightCommutingLiftGroupR7
open WeightedZeroGradeBlocksR3 (Weight Fiber)
open WeightFiberPermutationR6

variable (I : Type*) (w : I → ℤ) (e : Equiv.Perm I)

def indexGroup : Subgroup (Equiv.Perm I) where
  carrier := {u | (∀i j,w (u i)=w (u j) ↔ w i=w j) ∧ Commute u e}
  one_mem' := ⟨fun _ _ => Iff.rfl,Commute.one_left _⟩
  mul_mem' := by
    rintro u v ⟨hu,hue⟩ ⟨hv,hve⟩
    exact ⟨fun i j => (hu (v i) (v j)).trans (hv i j),hue.mul_left hve⟩
  inv_mem' := by
    rintro u ⟨hu,hue⟩
    refine ⟨?_,hue.inv_left⟩
    intro i j
    have h := hu (u.symm i) (u.symm j)
    simpa only [Equiv.apply_symm_apply,Equiv.Perm.inv_def] using h.symm

def projection : indexGroup I w e →* Equiv.Perm (Weight w) where
  toFun u := weightPermutation I w u.val u.property.1
  map_one' := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    let i : Fiber w a := ⟨Classical.choose a.property,Classical.choose_spec a.property⟩
    exact (weightPermutation_value I w _ _ a i).trans i.property
  map_mul' u v := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    let i : Fiber w a := ⟨Classical.choose a.property,Classical.choose_spec a.property⟩
    calc
      _=w (u.val (v.val i.val)) := weightPermutation_value I w _ _ a i
      _=_ := (weightPermutation_value I w u.val u.property.1 _
        (fiberEquiv I w v.val v.property.1 a _ rfl i)).symm

theorem projection_value (u : indexGroup I w e) (a : Weight w) (i : Fiber w a) :
    (projection I w e u a).val=w (u.val i.val) :=
  weightPermutation_value I w u.val u.property.1 a i

def liftableBlocks : Subgroup (Equiv.Perm (Weight w)) := (projection I w e).range

theorem exists_lift (b : liftableBlocks I w e) :
    ∃u : indexGroup I w e,projection I w e u=b.val := b.property

variable (B : Subgroup (Equiv.Perm (Weight w))) [IsMulCommutative B]
  (hB : B≤liftableBlocks I w e)

def blockReflection : Equiv.Perm (Weight w) :=
  AbelianOrbitReflectionR7.reflection B (Weight w)

theorem blockReflection_involutive : Function.Involutive (blockReflection I w B) :=
  AbelianOrbitReflectionR7.reflection_involutive B (Weight w)

theorem blockReflection_action (b : B) (a : Weight w) :
    blockReflection I w B (b.val a)=b.val.symm (blockReflection I w B a) :=
  AbelianOrbitReflectionR7.reflection_smul B (Weight w) b a

include hB in
theorem blockReflection_has_lift (a : Weight w) :
    ∃u : indexGroup I w e,projection I w e u a=blockReflection I w B a := by
  let c := AbelianOrbitReflectionR7.coordinate B (Weight w) a
  let b : B := c⁻¹*c⁻¹
  have hb : b.val∈liftableBlocks I w e := hB b.property
  obtain ⟨u,hu⟩ := hb
  refine ⟨u,?_⟩
  rw [hu]
  change b • a=AbelianOrbitReflectionR7.reflectFun B (Weight w) a
  change (c⁻¹*c⁻¹) • a=c⁻¹ • AbelianOrbitReflectionR7.anchor B (Weight w) (Quotient.mk _ a)
  conv_lhs => rw [←AbelianOrbitReflectionR7.coordinate_spec B (Weight w) a]
  rw [mul_smul,inv_smul_smul]

end Feit.WeightCommutingLiftGroupR7
