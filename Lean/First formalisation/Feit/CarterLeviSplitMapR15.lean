import Feit.CarterSplitRootCarrierR14

/-! Transport the actual Levi split through an injective group map. The
normalizer, disjointness and multiplication witnesses are derived for the
literal images; no target split is assumed. -/
noncomputable section
namespace Feit.CarterLeviSplitMapR15
open CarterSplitRootCarrierR14

variable {G H : Type*} [Group G] [Group H]

theorem map (f : G →* H) (hf : Function.Injective f)
    {L U : Subgroup G} (h : LeviSplit L U) :
    LeviSplit (L.map f) (U.map f) := by
  have hn : L ≤ Subgroup.normalizer U := le_sup_left.trans
    ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show U ≤ L ⊔ U from le_sup_right)).mp h.normal)
  have hm : L.map f ≤ Subgroup.normalizer (U.map f) :=
    (Subgroup.map_mono hn).trans (U.le_normalizer_map f)
  refine ⟨Subgroup.normal_subgroupOf_sup_of_le_normalizer hm, ?_, ?_⟩
  · rw [← Subgroup.map_inf L U f hf, h.disjoint, Subgroup.map_bot]
  · intro x
    have hx : (x : H) ∈ (L ⊔ U).map f := by
      rw [Subgroup.map_sup]
      exact x.property
    obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp hx
    obtain ⟨l, u, he⟩ := h.product ⟨y, hy⟩
    change y = (l : G) * (u : G) at he
    refine ⟨⟨f l, Subgroup.mem_map.mpr ⟨l, l.property, rfl⟩⟩,
      ⟨f u, Subgroup.mem_map.mpr ⟨u, u.property, rfl⟩⟩, ?_⟩
    change (x : H) = f (l : G) * f (u : G)
    rw [← map_mul, ← he, hxy]

end Feit.CarterLeviSplitMapR15
