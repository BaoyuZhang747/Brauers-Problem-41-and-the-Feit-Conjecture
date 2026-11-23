import Feit.CharacterCovarianceSubgroupR8
import Feit.SubgroupActionRestrictionR8

/-! Universal covariance lifted along a literal subgroup inclusion. The
existential lower automorphism is unique, and the resulting restriction
homomorphism has SAME-R covariance on the entire generated subgroup. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.RestrictedCharacterCovarianceR8
variable {G : Type*} {N : Type} [Group G] [Group N]
  (a : G →* MulAut N) (M : Subgroup N)
  (R : Irr M → N → ℂ) (S : Set (Irr M))

def lifts : Subgroup G where
  carrier := {g | ∃b : MulAut M,(∀m : M,(b m).val=a g m.val) ∧
    (a g,b)∈CharacterCovarianceSubgroupR8.compatible N M R S}
  one_mem' := by
    refine ⟨1,?_,?_⟩
    · intro m; rw [map_one]; rfl
    · simpa only [map_one,Prod.one_eq_mk] using (CharacterCovarianceSubgroupR8.compatible N M R S).one_mem
  mul_mem' := by
    rintro g h ⟨b,hb,hbc⟩ ⟨c,hc,hcc⟩
    refine ⟨b*c,?_,?_⟩
    · intro m
      change (b (c m)).val=a (g*h) m.val
      rw [hb,hc,map_mul,MulAut.mul_apply]
    · simpa only [map_mul,Prod.mk_mul_mk] using (CharacterCovarianceSubgroupR8.compatible N M R S).mul_mem hbc hcc
  inv_mem' := by
    rintro g ⟨b,hb,hbc⟩
    refine ⟨b⁻¹,?_,?_⟩
    · intro m
      rw [map_inv]
      have h := congrArg (a g).symm (hb (b.symm m))
      simpa only [MulAut.inv_apply,MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply] using h.symm
    · simpa only [map_inv,Prod.inv_mk] using (CharacterCovarianceSubgroupR8.compatible N M R S).inv_mem hbc

theorem lifts_le_preserves : lifts a M R S≤SubgroupActionRestrictionR8.preserves a M := by
  rintro g ⟨b,hb,_⟩
  exact SubgroupActionRestrictionR8.mem_of_square a M g b hb

theorem lowerHom_compatible (H : Subgroup G) (hH : H≤lifts a M R S) (g : H) :
    (a g.val,SubgroupActionRestrictionR8.lowerHom a M H (le_trans hH (lifts_le_preserves a M R S)) g)∈
      CharacterCovarianceSubgroupR8.compatible N M R S := by
  obtain ⟨b,hb,hbc⟩ := hH g.property
  rw [SubgroupActionRestrictionR8.lowerHom_eq a M H _ g b hb]
  exact hbc

theorem generated_le (H : Subgroup G) (T : Set G)
    (hH : H≤lifts a M R S) (hT : ∀x∈T,x∈lifts a M R S) :
    H⊔Subgroup.closure T≤lifts a M R S :=
  sup_le hH ((Subgroup.closure_le _).mpr hT)

end Feit.RestrictedCharacterCovarianceR8
