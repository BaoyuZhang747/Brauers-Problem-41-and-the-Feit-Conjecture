import Feit.CyclicCocycleTheorem

/-! The current `exc:cyclic-cocycle` allows an arbitrary finite acting group.
The retained primary/CRT theorem is used only on its actual abelian unit-action
image. No commutativity of the original group and no chosen homomorphic section
are assumed. All old source files and endpoints remain unchanged. -/

noncomputable section
namespace Feit.CyclicCocycleArbitraryGroupR54

variable {G R S : Type*} [Group G] [CommRing R] [CommRing S]

theorem equal_of_action_equal (u : G →* Rˣ) (a : G → R)
    (ha : ∀ x y, a (x * y) = a x + (u x : R) * a y)
    (hp : ∀ x, ∃ c : R, a x = ((u x : R) - 1) * c)
    (x y : G) (h : u x = u y) : a x = a y := by
  have hk : u (x⁻¹ * y) = 1 := by simp [h]
  obtain ⟨c, hc⟩ := hp (x⁻¹ * y)
  have hz : a (x⁻¹ * y) = 0 := by simpa [hk] using hc
  have he := ha x (x⁻¹ * y)
  simpa [hz] using he.symm

def imageCocycle (u : G →* Rˣ) (a : G → R) (x : u.range) : R :=
  a (Classical.choose x.property)

theorem imageCocycle_apply (u : G →* Rˣ) (a : G → R)
    (ha : ∀ x y, a (x * y) = a x + (u x : R) * a y)
    (hp : ∀ x, ∃ c : R, a x = ((u x : R) - 1) * c) (x : G) :
    imageCocycle u a (u.rangeRestrict x) = a x :=
  equal_of_action_equal u a ha hp _ x
    (Classical.choose_spec (u.rangeRestrict x).property)

theorem imageCocycle_isCocycle (u : G →* Rˣ) (a : G → R)
    (ha : ∀ x y, a (x * y) = a x + (u x : R) * a y)
    (hp : ∀ x, ∃ c : R, a x = ((u x : R) - 1) * c) :
    ScalarCocycle.IsCocycle u.range.subtype (imageCocycle u a) := by
  intro x y
  obtain ⟨g, rfl⟩ := u.rangeRestrict_surjective x
  obtain ⟨h, rfl⟩ := u.rangeRestrict_surjective y
  rw [← map_mul, imageCocycle_apply u a ha hp,
    imageCocycle_apply u a ha hp, imageCocycle_apply u a ha hp]
  exact ha g h

theorem imageCocycle_pointwise (u : G →* Rˣ) (a : G → R)
    (ha : ∀ x y, a (x * y) = a x + (u x : R) * a y)
    (hp : ∀ x, ∃ c : R, a x = ((u x : R) - 1) * c) :
    ScalarCocycle.IsPointwiseCoboundary u.range.subtype (imageCocycle u a) := by
  intro x
  obtain ⟨g, rfl⟩ := u.rangeRestrict_surjective x
  rw [imageCocycle_apply u a ha hp]
  exact hp g

def reduceAction (φ : R →+* S) (u : G →* Rˣ) : G →* Sˣ :=
  (Units.map φ.toMonoidHom).comp u

theorem reduced_image_range (φ : R →+* S) (u : G →* Rˣ) :
    (ScalarCocycle.mapAction φ u.range.subtype).range = (reduceAction φ u).range := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨g, hg⟩ := y.property
    refine ⟨g, ?_⟩
    change Units.map φ.toMonoidHom (u g) = x
    rw [hg]
    exact hy
  · rintro ⟨g, hg⟩
    exact ⟨u.rangeRestrict g, hg⟩

variable [Finite G] {n : ℕ}

theorem twice_is_coboundary (u : G →* (ZMod n)ˣ) (a : G → ZMod n)
    (ha : ∀ x y, a (x * y) = a x + (u x : ZMod n) * a y)
    (hp : ∀ x, ∃ c : ZMod n, a x = ((u x : ZMod n) - 1) * c) :
    ∃ c : ZMod n, ∀ x, 2 * a x = ((u x : ZMod n) - 1) * c := by
  letI : Finite u.range := Finite.of_surjective u.rangeRestrict u.rangeRestrict_surjective
  obtain ⟨c, hc⟩ := ScalarCocycle.cyclic_cocycle_twice
    u.range.subtype (imageCocycle u a)
    (imageCocycle_isCocycle u a ha hp) (imageCocycle_pointwise u a ha hp)
  refine ⟨c, fun x => ?_⟩
  have hh := hc (u.rangeRestrict x)
  change 2 * imageCocycle u a (u.rangeRestrict x) = ((u x : ZMod n) - 1) * c at hh
  rwa [imageCocycle_apply u a ha hp] at hh

theorem is_coboundary_of_two_primary_cyclic
    (u : G →* (ZMod n)ˣ) (a : G → ZMod n)
    (ha : ∀ x y, a (x * y) = a x + (u x : ZMod n) * a y)
    (hp : ∀ x, ∃ c : ZMod n, a x = ((u x : ZMod n) - 1) * c)
    (hcyc : IsCyclic (reduceAction (ScalarCocycle.twoPrimaryReduction n) u).range) :
    ∃ c : ZMod n, ∀ x, a x = ((u x : ZMod n) - 1) * c := by
  letI : Finite u.range := Finite.of_surjective u.rangeRestrict u.rangeRestrict_surjective
  have hi : IsCyclic
      (ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) u.range.subtype).range := by
    rw [reduced_image_range]
    exact hcyc
  obtain ⟨c, hc⟩ := ScalarCocycle.cyclic_cocycle_of_two_primary_cyclic
    u.range.subtype (imageCocycle u a)
    (imageCocycle_isCocycle u a ha hp) (imageCocycle_pointwise u a ha hp) hi
  refine ⟨c, fun x => ?_⟩
  have hh := hc (u.rangeRestrict x)
  change imageCocycle u a (u.rangeRestrict x) = ((u x : ZMod n) - 1) * c at hh
  rwa [imageCocycle_apply u a ha hp] at hh

theorem is_coboundary_of_subgroup (u : G →* (ZMod n)ˣ) (a : G → ZMod n)
    (ha : ∀ x y, a (x * y) = a x + (u x : ZMod n) * a y)
    (hp : ∀ x, ∃ c : ZMod n, a x = ((u x : ZMod n) - 1) * c)
    (D : Subgroup G)
    (himage : ∀ x, ∃ y : D,
      reduceAction (ScalarCocycle.twoPrimaryReduction n) u y =
      reduceAction (ScalarCocycle.twoPrimaryReduction n) u x)
    (hD : ∃ c : ZMod n, ∀ y : D, a y = ((u y : ZMod n) - 1) * c) :
    ∃ c : ZMod n, ∀ x, a x = ((u x : ZMod n) - 1) * c := by
  letI : Finite u.range := Finite.of_surjective u.rangeRestrict u.rangeRestrict_surjective
  let D' : Subgroup u.range := D.map u.rangeRestrict
  have hd : ∃ c : ZMod n, ∀ y : D',
      imageCocycle u a y = (((y.val : (ZMod n)ˣ) : ZMod n) - 1) * c := by
    obtain ⟨c, hc⟩ := hD
    refine ⟨c, fun y => ?_⟩
    obtain ⟨g, hg, he⟩ := y.property
    rw [← he, imageCocycle_apply u a ha hp]
    exact hc ⟨g, hg⟩
  have hi : ∀ x : u.range, ∃ y : D',
      ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) u.range.subtype y =
      ScalarCocycle.mapAction (ScalarCocycle.twoPrimaryReduction n) u.range.subtype x := by
    intro x
    obtain ⟨g, rfl⟩ := u.rangeRestrict_surjective x
    obtain ⟨y, hy⟩ := himage g
    exact ⟨⟨u.rangeRestrict y, ⟨y, y.property, rfl⟩⟩, hy⟩
  obtain ⟨c, hc⟩ := ScalarCocycle.cyclic_cocycle_of_subgroup
    u.range.subtype (imageCocycle u a)
    (imageCocycle_isCocycle u a ha hp) (imageCocycle_pointwise u a ha hp) D' hi hd
  refine ⟨c, fun x => ?_⟩
  have hh := hc (u.rangeRestrict x)
  change imageCocycle u a (u.rangeRestrict x) = ((u x : ZMod n) - 1) * c at hh
  rwa [imageCocycle_apply u a ha hp] at hh

end Feit.CyclicCocycleArbitraryGroupR54
