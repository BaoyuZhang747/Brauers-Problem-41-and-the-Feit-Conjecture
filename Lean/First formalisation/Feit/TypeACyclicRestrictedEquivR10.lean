import Feit.TypeACyclicFixedEquivR10

/-! The actual zero-coordinate cyclic equivalences restrict to constant
subgroup intersections. The forward/right and backward/left membership
obligations are explicit; applications derive them for determinant-one and
SAME-weight centralizers using the actual local matrix automorphisms. -/
noncomputable section
namespace Feit.TypeACyclicRestrictedEquivR10
open LangFixedTransporterR3 TypeACyclicFixedEquivR10
variable (G : Type) [Group G] (K : Subgroup G)

theorem power_mem (f : MulAut G) (hf : ∀x∈K,f x∈K) (m : ℕ) (x : G) (hx : x∈K) :
    (f^m) x∈K := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [pow_succ',MulAut.mul_apply]
    exact hf _ ih

variable (n : ℕ) (f wrap : MulAut G)

/-- RIGHT fixed tuples in K correspond to the actual ordered return fixed points in K. -/
def rightRestrictedEquiv (hf : ∀x∈K,f x∈K) :
    (fixedSubgroup (rightAut G n f wrap) ⊓ Subgroup.pi Set.univ (fun _=>K) : Subgroup (Fin (n+1)→G))≃*
      (fixedSubgroup (rightReturn G n f wrap) ⊓ K : Subgroup G) where
  toFun x := ⟨x.val 0,right_first_fixed G n f wrap ⟨x.val,x.property.1⟩,
    x.property.2 0 (Set.mem_univ 0)⟩
  invFun x := ⟨forwardTuple G n f x.val,
    forward_fixed G n f wrap ⟨x.val,x.property.1⟩,by
      intro i hi
      exact power_mem G K f hf i.val x.val x.property.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact (right_fixed_coordinates G n f wrap ⟨x.val,x.property.1⟩ i).symm
  right_inv x := Subtype.ext rfl
  map_mul' x y := Subtype.ext rfl

/-- LEFT reconstruction uses inverse local point maps, retaining the same K. -/
def leftRestrictedEquiv (hf : ∀x∈K,f.symm x∈K) :
    (fixedSubgroup (leftAut G n f wrap) ⊓ Subgroup.pi Set.univ (fun _=>K) : Subgroup (Fin (n+1)→G))≃*
      (fixedSubgroup (leftReturn G n f wrap) ⊓ K : Subgroup G) where
  toFun x := ⟨x.val 0,left_first_fixed G n f wrap ⟨x.val,x.property.1⟩,
    x.property.2 0 (Set.mem_univ 0)⟩
  invFun x := ⟨backwardTuple G n f x.val,
    backward_fixed G n f wrap ⟨x.val,x.property.1⟩,by
      intro i hi
      exact power_mem G K f.symm hf i.val x.val x.property.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact (left_fixed_coordinates G n f wrap ⟨x.val,x.property.1⟩ i).symm
  right_inv x := Subtype.ext rfl
  map_mul' x y := Subtype.ext rfl

@[simp] theorem rightRestrictedEquiv_zero (hf : ∀x∈K,f x∈K)
    (x : (fixedSubgroup (rightAut G n f wrap) ⊓ Subgroup.pi Set.univ (fun _=>K) : Subgroup (Fin (n+1)→G))) :
    (rightRestrictedEquiv G K n f wrap hf x).val=x.val 0 := rfl

@[simp] theorem leftRestrictedEquiv_zero (hf : ∀x∈K,f.symm x∈K)
    (x : (fixedSubgroup (leftAut G n f wrap) ⊓ Subgroup.pi Set.univ (fun _=>K) : Subgroup (Fin (n+1)→G))) :
    (leftRestrictedEquiv G K n f wrap hf x).val=x.val 0 := rfl

end Feit.TypeACyclicRestrictedEquivR10
