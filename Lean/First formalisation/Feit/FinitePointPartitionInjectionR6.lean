import Feit.FinitePointPartitionLabelsR6

/-! Zero extension of actual finite point partitions through an injective
equivariant map. Both finite support and permutation invariance are proved;
this embeds a finite-torus label in the full scalar group and, independently,
in the squared-Frobenius fixed torus used by a unitary outside Levi factor. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FinitePointPartitionInjectionR6

variable {X Y : Type*} (j : X → Y) (hj : Function.Injective j) (P : X → YoungDiagram)

def push : Y → YoungDiagram := Function.extend j P (fun _ => ⊥)

include hj in
@[simp] theorem push_apply (x : X) : push j P (j x)=P x := hj.extend_apply P (fun _ => ⊥) x

theorem push_of_not_mem_range (y : Y) (hy : y∉Set.range j) : push j P y=⊥ :=
  Function.extend_apply' P (fun _ => ⊥) y hy

theorem support_subset_range : {y:Y | push j P y≠⊥}⊆Set.range j := by
  intro y hy
  by_contra hn
  exact hy (push_of_not_mem_range j P y hn)

theorem support_finite [Finite X] : Set.Finite {y:Y | push j P y≠⊥} :=
  (Set.finite_range j).subset (support_subset_range j P)

include hj in
theorem push_comp {Z : Type*} (k : Y → Z) (hk : Function.Injective k) :
    push k (push j P)=push (k∘j) P :=
  (hj.extend_comp hk P (fun _ => ⊥)).symm

variable (f : Equiv.Perm X) (g : Equiv.Perm Y) (hsquare : ∀x,j (f x)=g (j x))

include hsquare in
theorem range_invariant (y : Y) : g y∈Set.range j ↔ y∈Set.range j := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨f.symm x,?_⟩
    apply g.injective
    rw [← hsquare,f.apply_symm_apply,hx]
  · rintro ⟨x,rfl⟩
    exact ⟨f x,hsquare x⟩

include hj hsquare in
theorem push_invariant (hP : ∀x,P (f x)=P x) (y : Y) :
    push j P (g y)=push j P y := by
  by_cases hy : y∈Set.range j
  · obtain ⟨x,rfl⟩ := hy
    rw [← hsquare,push_apply j hj,push_apply j hj,hP]
  · have hgy : g y∉Set.range j := by
      simpa only [range_invariant j f g hsquare] using hy
    rw [push_of_not_mem_range j P (g y) hgy,push_of_not_mem_range j P y hy]

omit f g hsquare in
include hj in
theorem push_sum [Fintype X] [Fintype Y] :
    ∑y:Y,(push j P y).card=∑x:X,(P x).card := by
  symm
  apply Fintype.sum_of_injective j hj
  · intro y hy
    rw [push_of_not_mem_range j P y hy]
    rfl
  · intro x
    rw [push_apply j hj]

end Feit.FinitePointPartitionInjectionR6
