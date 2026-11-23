import Feit.ScalarCocycle
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Pointwise trivial scalar cocycles

The action-image descent, cyclic-image and order-two calculations in
`exc:cyclic-cocycle`. These are ring calculations with actual group actions;
the classification of primary unit groups is supplied separately.
-/

namespace Feit.ScalarCocycle

variable {Γ R : Type*} [CommGroup Γ] [CommRing R]
  (u : Γ →* Rˣ) (a : Γ → R)

def IsPointwiseCoboundary : Prop :=
  ∀ σ, ∃ c : R, a σ = ((u σ : R) - 1) * c

def IsCoboundary : Prop :=
  ∃ c : R, ∀ σ, a σ = ((u σ : R) - 1) * c

theorem eq_zero_of_action_eq_one (hp : IsPointwiseCoboundary u a)
    (σ : Γ) (hσ : u σ = 1) : a σ = 0 := by
  obtain ⟨c, hc⟩ := hp σ
  simpa [hσ] using hc

/-- Pointwise triviality forces the cocycle to depend only on the action. -/
theorem eq_of_action_eq (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a)
    (σ τ : Γ) (h : u σ = u τ) : a σ = a τ := by
  have hk : u (σ⁻¹ * τ) = 1 := by simp [h]
  have hz := eq_zero_of_action_eq_one u a hp (σ⁻¹ * τ) hk
  have he := ha σ (σ⁻¹ * τ)
  simpa [hz] using he.symm

theorem pow_eq_coboundary (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a)
    (δ : Γ) (c : R) (hc : a δ = ((u δ : R) - 1) * c) (n : ℕ) :
    a (δ ^ n) = ((u (δ ^ n) : R) - 1) * c := by
  induction n with
  | zero => simpa using eq_zero_of_action_eq_one u a hp 1 (map_one u)
  | succ n ih =>
    rw [pow_succ, ha, ih, hc, map_mul, Units.val_mul]
    ring

/-- A cyclic action image suffices; the acting group need not be cyclic. -/
theorem isCoboundary_of_cyclic_range [Finite Γ] [IsCyclic u.range]
    (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a) : IsCoboundary u a := by
  let : Finite u.range := Finite.of_surjective u.rangeRestrict u.rangeRestrict_surjective
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := u.range)
  obtain ⟨δ, hδ⟩ := g.property
  obtain ⟨c, hc⟩ := hp δ
  refine ⟨c, fun σ => ?_⟩
  obtain ⟨n, hn⟩ := hg ⟨u σ, ⟨σ, rfl⟩⟩
  have he : u (δ ^ n) = u σ := by
    simpa [hδ] using congrArg Subtype.val hn
  rw [← eq_of_action_eq u a ha hp (δ ^ n) σ he]
  simpa only [he] using pow_eq_coboundary u a ha hp δ c hc n

/-- If minus one occurs in the action image, twice the cocycle is a
coboundary, with a single constant for the whole acting group. -/
theorem twice_isCoboundary_of_neg_one
    (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a)
    (δ : Γ) (hδ : (u δ : R) = -1) : IsCoboundary u (fun σ => 2 * a σ) := by
  obtain ⟨c, hc⟩ := hp δ
  refine ⟨2 * c, fun σ => ?_⟩
  calc
    2 * a σ = -(((u δ : R) - 1) * a σ) := by rw [hδ]; ring
    _ = -(((u σ : R) - 1) * a δ) := by
      rw [displacement_identity u a ha δ σ]
    _ = ((u σ : R) - 1) * (2 * c) := by rw [hc, hδ]; ring

/-- A subgroup with the entire action image detects coboundaries. -/
theorem isCoboundary_of_subgroup_action_image
    (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a)
    (Δ : Subgroup Γ) (himage : ∀ σ, ∃ δ : Δ, u δ = u σ)
    (hc : ∃ c : R, ∀ δ : Δ, a δ = ((u δ : R) - 1) * c) :
    IsCoboundary u a := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, fun σ => ?_⟩
  obtain ⟨δ, hδ⟩ := himage σ
  rw [← eq_of_action_eq u a ha hp δ σ hδ, hc δ, hδ]

end Feit.ScalarCocycle
