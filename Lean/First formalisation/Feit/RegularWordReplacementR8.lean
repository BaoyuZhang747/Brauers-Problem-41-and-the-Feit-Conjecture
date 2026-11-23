import Feit.LeftCentralizerRationalizationR7

/-! Left multiplication inside the retained subgroup preserves the actual
subgroup generated with two corrected words. No action is quotiented out. -/
noncomputable section
namespace Feit.RegularWordReplacementR8
variable {G : Type*} [Group G]
theorem pair_left (L : Subgroup G) (l m a t : G) (hl : l∈L) (hm : m∈L) :
    L⊔Subgroup.closure ({l*a,m*t}:Set G)=L⊔Subgroup.closure ({a,t}:Set G) := by
  rw [←Set.singleton_union,←Set.singleton_union,Subgroup.closure_union,Subgroup.closure_union]
  simp only [←Subgroup.zpowers_eq_closure]
  rw [←sup_assoc,←sup_assoc,LeftCentralizerRationalizationR7.join_zpowers_left L l a hl]
  exact LeftCentralizerRationalizationR7.join_zpowers_left _ m t (Subgroup.mem_sup_left hm)
end Feit.RegularWordReplacementR8
