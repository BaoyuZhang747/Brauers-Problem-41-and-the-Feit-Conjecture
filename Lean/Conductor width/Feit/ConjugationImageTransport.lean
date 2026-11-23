import Feit.OuterActions

/-!
Transport the actual ambient conjugation image through an explicit normal
group isomorphism. The image equality is derived from elementwise action
compatibility, including the exact prescribed-subgroup case.
-/
noncomputable section
namespace Feit

variable {E N : Type*} [Group E] [Group N] (L : Subgroup E) [L.Normal]
  (e : L ≃* N) (r : E →* MulAut N)
  (hcompat : ∀ g n, e (conjugationAction L g n) = r g (e n))

include hcompat in
theorem conjugationAction_congr (g : E) :
    MulAut.congr e (conjugationAction L g) = r g := by
  apply MulEquiv.ext
  intro n
  obtain ⟨m, rfl⟩ := e.surjective n
  change e (conjugationAction L g (e.symm (e m))) = r g (e m)
  rw [e.symm_apply_apply]
  exact hcompat g m

include hcompat in
theorem conjugationImage_map_congr :
    (conjugationImage L).map (MulAut.congr e).toMonoidHom = r.range := by
  change (conjugationAction L).range.map _ = _
  rw [← MonoidHom.range_comp]
  congr 1
  apply MonoidHom.ext
  intro g
  exact conjugationAction_congr L e r hcompat g

include hcompat in
theorem conjugationImage_membership (a : MulAut N) :
    a ∈ (conjugationImage L).map (MulAut.congr e).toMonoidHom ↔
      ∃ g : E, r g = a := by
  rw [conjugationImage_map_congr L e r hcompat]
  rfl

/-- Surjectivity onto an actual subgroup identifies the entire transported
conjugation image with that prescribed subgroup. -/
theorem conjugationImage_map_congr_of_surjective
    (A : Subgroup (MulAut N)) (a : E →* A) (ha : Function.Surjective a)
    (h : ∀ g n, e (conjugationAction L g n) = (a g : MulAut N) (e n)) :
    (conjugationImage L).map (MulAut.congr e).toMonoidHom = A := by
  rw [conjugationImage_map_congr L e (A.subtype.comp a) h]
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact (a g).property
  · intro hf
    obtain ⟨g, hg⟩ := ha ⟨f, hf⟩
    exact ⟨g, congrArg Subtype.val hg⟩

end Feit
