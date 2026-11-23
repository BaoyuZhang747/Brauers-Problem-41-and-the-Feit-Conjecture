import Feit.CyclicCocycleTheorem
import Feit.ScalarCocycleDescent

/-! The finite cyclic-cocycle calculation applies to an arbitrary acting
group, since a pointwise-trivial cocycle factors through its finite unit
action. In particular the full cyclotomic coefficient group is allowed. -/

noncomputable section
namespace Feit.ScalarCocycle

variable {Γ : Type*} [CommGroup Γ] {n : ℕ}
  (u : Γ →* (ZMod n)ˣ) (a : Γ → ZMod n)
  (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a)

include ha hp

theorem cyclic_cocycle_twice_any_group : IsCoboundary u (fun σ => 2 * a σ) := by
  obtain ⟨c, hc⟩ := cyclic_cocycle_twice u.range.subtype (actionImageCocycle u a)
    (actionImageCocycle_isCocycle u a ha hp) (actionImageCocycle_pointwise u a ha hp)
  refine ⟨c, fun σ => ?_⟩
  have hh := hc (u.rangeRestrict σ)
  change 2 * actionImageCocycle u a (u.rangeRestrict σ) = ((u σ : ZMod n) - 1) * c at hh
  rwa [actionImageCocycle_apply u a ha hp] at hh

theorem cyclic_cocycle_of_two_primary_cyclic_any_group
    (hcyc : IsCyclic (mapAction (twoPrimaryReduction n) u).range) :
    IsCoboundary u a := by
  apply isCoboundary_of_actionImage u a ha hp
  apply cyclic_cocycle_of_two_primary_cyclic u.range.subtype (actionImageCocycle u a)
    (actionImageCocycle_isCocycle u a ha hp) (actionImageCocycle_pointwise u a ha hp)
  rw [mapAction_range_actionImage]
  exact hcyc

theorem cyclic_cocycle_of_subgroup_any_group (Δ : Subgroup Γ)
    (himage : ∀ σ, ∃ δ : Δ,
      mapAction (twoPrimaryReduction n) u δ = mapAction (twoPrimaryReduction n) u σ)
    (hΔ : ∃ c : ZMod n, ∀ δ : Δ, a δ = ((u δ : ZMod n) - 1) * c) :
    IsCoboundary u a := by
  apply isCoboundary_of_actionImage u a ha hp
  let Δ' : Subgroup u.range := Δ.map u.rangeRestrict
  apply cyclic_cocycle_of_subgroup u.range.subtype (actionImageCocycle u a)
    (actionImageCocycle_isCocycle u a ha hp) (actionImageCocycle_pointwise u a ha hp) Δ'
  · intro x
    obtain ⟨σ, rfl⟩ := u.rangeRestrict_surjective x
    obtain ⟨δ, hδ⟩ := himage σ
    refine ⟨⟨u.rangeRestrict δ, ⟨δ, δ.property, rfl⟩⟩, ?_⟩
    exact hδ
  · obtain ⟨c, hc⟩ := hΔ
    refine ⟨c, fun δ => ?_⟩
    obtain ⟨σ, hσ, he⟩ := δ.property
    have hh := hc ⟨σ, hσ⟩
    change actionImageCocycle u a δ.val = (((δ.val : (ZMod n)ˣ) : ZMod n) - 1) * c
    rw [← he, actionImageCocycle_apply u a ha hp]
    exact hh

end Feit.ScalarCocycle
