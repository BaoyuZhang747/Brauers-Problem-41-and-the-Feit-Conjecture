import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Descent of a genuine action map and the full inverse image of an embedded target group. -/
noncomputable section
namespace Feit.QuotientActionPreimage

variable {E G A : Type*} [Group E] [Group G] [Group A]
  (W : Subgroup E) [W.Normal] (r : E →* G) (hW : W ≤ r.ker)

def descended : E ⧸ W →* G := QuotientGroup.lift W r hW

@[simp] theorem descended_mk (g : E) : descended W r hW (QuotientGroup.mk' W g) = r g := rfl

theorem descended_range : (descended W r hW).range = r.range := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W x
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk' W g, rfl⟩

variable (j : A →* G) (hj : Function.Injective j)

/-- The whole inverse image, not an arbitrarily chosen lifting subgroup. -/
def fullPreimage : Subgroup (E ⧸ W) := j.range.comap (descended W r hW)

def preimageToRange : fullPreimage W r hW j →* j.range where
  toFun x := ⟨descended W r hW x, x.property⟩
  map_one' := by apply Subtype.ext; exact map_one (descended W r hW)
  map_mul' x y := by apply Subtype.ext; exact map_mul (descended W r hW) (x : E ⧸ W) (y : E ⧸ W)

def targetEquivRange : A ≃* j.range :=
  MulEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩

/-- The actual action onto the prescribed target, obtained using its faithful embedding. -/
def targetAction : fullPreimage W r hW j →* A :=
  (targetEquivRange j hj).symm.toMonoidHom.comp (preimageToRange W r hW j)

@[simp] theorem targetAction_spec (x : fullPreimage W r hW j) :
    j (targetAction W r hW j hj x) = descended W r hW x := by
  exact congrArg Subtype.val ((targetEquivRange j hj).apply_symm_apply (preimageToRange W r hW j x))

theorem targetAction_surjective (hcover : j.range ≤ r.range) :
    Function.Surjective (targetAction W r hW j hj) := by
  intro a
  obtain ⟨g, hg⟩ := hcover (show j a ∈ j.range from ⟨a, rfl⟩)
  have hmem : QuotientGroup.mk' W g ∈ fullPreimage W r hW j := by
    change r g ∈ j.range
    rw [hg]
    exact ⟨a, rfl⟩
  refine ⟨⟨QuotientGroup.mk' W g, hmem⟩, ?_⟩
  apply hj
  rw [targetAction_spec]
  exact hg

/-- All of the original normal image is retained whenever its actual action
already belongs to the target action group. -/
theorem normalImage_le (M : Subgroup E) (hM : ∀ m : M, r m ∈ j.range) :
    M.map (QuotientGroup.mk' W) ≤ fullPreimage W r hW j := by
  rintro _ ⟨m, hm, rfl⟩
  exact hM ⟨m, hm⟩

theorem kernel_le_fullPreimage : (descended W r hW).ker ≤ fullPreimage W r hW j := by
  intro x hx
  change descended W r hW x ∈ j.range
  rw [show descended W r hW x = 1 from hx]
  exact j.range.one_mem

end Feit.QuotientActionPreimage
