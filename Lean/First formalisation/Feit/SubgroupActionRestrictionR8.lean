import Feit.FiniteHeisenbergIsomorphismR3

/-! A genuine group action restricts to a subgroup whenever its generators
preserve it. The resulting lower action is a homomorphism with a literal
inclusion square, independently of choices of generator descriptions. -/
noncomputable section
namespace Feit.SubgroupActionRestrictionR8
variable {G N : Type*} [Group G] [Group N]
  (a : G →* MulAut N) (M : Subgroup N)

def preserves : Subgroup G where
  carrier := {g | ∀n,a g n∈M ↔n∈M}
  one_mem' := by intro n; simp only [map_one]; rfl
  mul_mem' := by
    intro g h hg hh n
    rw [map_mul,MulAut.mul_apply,hg,hh]
  inv_mem' := by
    intro g hg n
    have h := hg (a g⁻¹ n)
    rw [←MulAut.mul_apply,←map_mul,mul_inv_cancel,map_one] at h
    exact h.symm

theorem mem_of_square (g : G) (b : MulAut M)
    (hsquare : ∀m : M,(b m).val=a g m.val) : g∈preserves a M := by
  intro n
  constructor
  · intro hn
    obtain ⟨m,hm⟩ := b.surjective ⟨a g n,hn⟩
    have he : a g m.val=a g n := (hsquare m).symm.trans (congrArg Subtype.val hm)
    exact (a g).injective he ▸ m.property
  · intro hn
    rw [←hsquare ⟨n,hn⟩]
    exact (b ⟨n,hn⟩).property

def lowerHom (H : Subgroup G) (hH : H≤preserves a M) : H →* MulAut M where
  toFun g := FiniteHeisenbergIsomorphismR3.restriction M M (a g.val) (hH g.property)
  map_one' := by
    apply MulEquiv.ext
    intro m
    apply Subtype.ext
    change a 1 m.val=m.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro m
    apply Subtype.ext
    change a (g.val*h.val) m.val=a g.val (a h.val m.val)
    rw [map_mul,MulAut.mul_apply]

@[simp] theorem lowerHom_val (H : Subgroup G) (hH : H≤preserves a M)
    (g : H) (m : M) : (lowerHom a M H hH g m).val=a g.val m.val := rfl

theorem lowerHom_eq (H : Subgroup G) (hH : H≤preserves a M)
    (g : H) (b : MulAut M) (hsquare : ∀m : M,(b m).val=a g.val m.val) :
    lowerHom a M H hH g=b := by
  apply MulEquiv.ext
  intro m
  apply Subtype.ext
  exact (hsquare m).symm

def pairedHom (H : Subgroup G) (hH : H≤preserves a M) : H →* (MulAut N × MulAut M) :=
  (a.comp H.subtype).prod (lowerHom a M H hH)

theorem generated_preserves (H : Subgroup G) (T : Set G)
    (hH : H≤preserves a M) (hT : ∀x∈T,x∈preserves a M) :
    H⊔Subgroup.closure T≤preserves a M :=
  sup_le hH ((Subgroup.closure_le _).mpr hT)

end Feit.SubgroupActionRestrictionR8
