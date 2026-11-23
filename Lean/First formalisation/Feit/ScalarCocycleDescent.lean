import Feit.ScalarCocyclePrimaryPointwise

/-! Literal factorization of a pointwise-trivial cocycle through its action
image. This allows finite action-image arguments for an infinite absolute
coefficient group without choosing a homomorphic section of a Galois map. -/

noncomputable section
namespace Feit.ScalarCocycle

variable {Γ R S : Type*} [CommGroup Γ] [CommRing R] [CommRing S]
  (u : Γ →* Rˣ) (a : Γ → R)

def actionImageCocycle (x : u.range) : R := a (Classical.choose x.property)

theorem actionImageCocycle_apply (ha : IsCocycle u a)
    (hp : IsPointwiseCoboundary u a) (σ : Γ) :
    actionImageCocycle u a (u.rangeRestrict σ) = a σ :=
  eq_of_action_eq u a ha hp _ σ (Classical.choose_spec (u.rangeRestrict σ).property)

theorem actionImageCocycle_isCocycle (ha : IsCocycle u a)
    (hp : IsPointwiseCoboundary u a) :
    IsCocycle u.range.subtype (actionImageCocycle u a) := by
  intro x y
  obtain ⟨σ, rfl⟩ := u.rangeRestrict_surjective x
  obtain ⟨τ, rfl⟩ := u.rangeRestrict_surjective y
  rw [← map_mul, actionImageCocycle_apply u a ha hp,
    actionImageCocycle_apply u a ha hp, actionImageCocycle_apply u a ha hp]
  exact ha σ τ

theorem actionImageCocycle_pointwise (ha : IsCocycle u a)
    (hp : IsPointwiseCoboundary u a) :
    IsPointwiseCoboundary u.range.subtype (actionImageCocycle u a) := by
  intro x
  obtain ⟨σ, rfl⟩ := u.rangeRestrict_surjective x
  rw [actionImageCocycle_apply u a ha hp]
  exact hp σ

theorem isCoboundary_of_actionImage (ha : IsCocycle u a)
    (hp : IsPointwiseCoboundary u a)
    (h : IsCoboundary u.range.subtype (actionImageCocycle u a)) : IsCoboundary u a := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun σ => ?_⟩
  have hh := hc (u.rangeRestrict σ)
  change actionImageCocycle u a (u.rangeRestrict σ) = ((u σ : R) - 1) * c at hh
  rwa [actionImageCocycle_apply u a ha hp] at hh

/-- Reduction of the faithful image has exactly the original reduced
image; no section homomorphism is introduced. -/
theorem mapAction_range_actionImage (φ : R →+* S) :
    (mapAction φ u.range.subtype).range = (mapAction φ u).range := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨σ, hσ⟩ := y.property
    refine ⟨σ, ?_⟩
    change Units.map φ.toMonoidHom (u σ) = x
    rw [hσ]
    exact hy
  · rintro ⟨σ, hσ⟩
    exact ⟨u.rangeRestrict σ, hσ⟩

end Feit.ScalarCocycle
