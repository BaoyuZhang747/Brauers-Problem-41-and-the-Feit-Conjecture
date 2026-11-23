import Feit.ConductorWidthInvolutions

/-! Literal inclusion of a binary involution subspace in its original group. -/

noncomputable section
namespace Feit.ConductorWidth

variable {A : Type*} [CommGroup A]

def spaceInclusion (U : Submodule (ZMod 2) (TwoTorsionSpace A)) : Multiplicative U →* A where
  toFun u := (u.toAdd.val.toMul : A)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem spaceInclusion_apply (U : Submodule (ZMod 2) (TwoTorsionSpace A)) (u : U) :
    spaceInclusion U (Multiplicative.ofAdd u) = (u.val.toMul : A) := rfl

theorem spaceInclusion_injective (U : Submodule (ZMod 2) (TwoTorsionSpace A)) :
    Function.Injective (spaceInclusion U) := by
  intro x y h
  change x.toAdd = y.toAdd
  apply Subtype.ext
  apply Additive.toMul.injective
  exact Subtype.ext h

def spaceSubgroup (U : Submodule (ZMod 2) (TwoTorsionSpace A)) : Subgroup A :=
  (spaceInclusion U).range

theorem mem_spaceSubgroup_iff (U : Submodule (ZMod 2) (TwoTorsionSpace A)) (a : A) :
    a ∈ spaceSubgroup U ↔ ∃ u : U, (u.val.toMul : A) = a := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u.toAdd, hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨Multiplicative.ofAdd u, hu⟩

theorem spaceSubgroup_pow_two (U : Submodule (ZMod 2) (TwoTorsionSpace A))
    (a : A) (ha : a ∈ spaceSubgroup U) : a ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := (mem_spaceSubgroup_iff U a).mp ha
  exact u.val.toMul.property

theorem spaceInclusion_eq_one_iff (U : Submodule (ZMod 2) (TwoTorsionSpace A)) (u : U) :
    (u.val.toMul : A) = 1 ↔ u = 0 := by
  constructor
  · intro h
    exact spaceInclusion_injective U
      (show spaceInclusion U (Multiplicative.ofAdd u) = spaceInclusion U 1 by simpa using h)
  · intro h
    subst u
    rfl

end Feit.ConductorWidth
