import Feit.MatchedPairs

/-!
# Actual group maps for a matched pair pulled back over its normal group

The ambient homomorphism need not be surjective. Surjectivity on the normal
group suffices for the matched subgroup geometry and for the image of every
new centralizer element to lie in the original full centralizer.
-/

namespace Feit.MatchedSurjectivePullback

variable {E Ω : Type*} [Group E] [Group Ω]
  (f : E →* Ω) (L : Subgroup E) (N H : Subgroup Ω)

/-- The actual restriction to the prescribed normal groups. -/
def normalMap (hLN : L ≤ N.comap f) : L →* N where
  toFun l := ⟨f l, hLN l.property⟩
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul x y)

@[simp] theorem normalMap_coe (hLN : L ≤ N.comap f) (l : L) :
    (normalMap f L N hLN l : Ω) = f l := rfl

/-- Equality of the actual image gives surjectivity of the restricted map. -/
theorem normalMap_surjective (hLN : L ≤ N.comap f) (hmap : L.map f = N) :
    Function.Surjective (normalMap f L N hLN) := by
  intro n
  have hn : (n : Ω) ∈ L.map f := hmap.symm ▸ n.property
  obtain ⟨l, hl, he⟩ := hn
  exact ⟨⟨l, hl⟩, Subtype.ext he⟩

/-- The lower map is the literal restriction to the full inverse image. -/
def lowerMap : H.comap f →* H where
  toFun h := ⟨f h, h.property⟩
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul x y)

@[simp] theorem lowerMap_coe (h : H.comap f) : (lowerMap f H h : Ω) = f h := rfl

/-- Normal/lower intersection map, on the actual ambient intersections. -/
def intersectionMap (hLN : L ≤ N.comap f) :
    (L ⊓ H.comap f : Subgroup E) →* (N ⊓ H : Subgroup Ω) where
  toFun m := ⟨f m, hLN m.property.1, m.property.2⟩
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul x y)

theorem intersectionMap_surjective (hLN : L ≤ N.comap f)
    (hsurj : Function.Surjective (normalMap f L N hLN)) :
    Function.Surjective (intersectionMap f L N H hLN) := by
  intro m
  obtain ⟨l, hl⟩ := hsurj ⟨(m : Ω), m.property.1⟩
  have he : f (l : E) = (m : Ω) := congrArg Subtype.val hl
  refine ⟨⟨(l : E), l.property, ?_⟩, Subtype.ext he⟩
  change f (l : E) ∈ H
  rw [he]
  exact m.property.2

/-- Surjectivity on the normal group maps the full new centralizer into the old one. -/
def centralizerMap (hLN : L ≤ N.comap f)
    (hsurj : Function.Surjective (normalMap f L N hLN)) :
    Subgroup.centralizer (L : Set E) →* Subgroup.centralizer (N : Set Ω) where
  toFun d := ⟨f d, by
    intro n hn
    obtain ⟨l, hl⟩ := hsurj ⟨n, hn⟩
    have he : f (l : E) = n := congrArg Subtype.val hl
    rw [← he, ← map_mul, ← map_mul]
    exact congrArg f (d.property l l.property)⟩
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul x y)

@[simp] theorem centralizerMap_coe (hLN : L ≤ N.comap f)
    (hsurj : Function.Surjective (normalMap f L N hLN))
    (d : Subgroup.centralizer (L : Set E)) :
    (centralizerMap f L N hLN hsurj d : Ω) = f d := rfl

/-- The matched geometry follows from its original counterpart and actual
surjectivity on the normal group. No centralizer equality is assumed. -/
theorem geometry [L.Normal] (P : MatchedPairGeometry N H)
    (hLN : L ≤ N.comap f) (hsurj : Function.Surjective (normalMap f L N hLN)) :
    MatchedPairGeometry L (H.comap f) where
  normal := inferInstance
  centralizer_le := by
    intro d hd
    exact P.centralizer_le (centralizerMap f L N hLN hsurj ⟨d, hd⟩).property
  factor g := by
    obtain ⟨n, h, he⟩ := P.factor (f g)
    obtain ⟨l, hl⟩ := hsurj n
    have he' : f (l : E) = (n : Ω) := congrArg Subtype.val hl
    have hm : (l : E)⁻¹ * g ∈ H.comap f := by
      change f ((l : E)⁻¹ * g) ∈ H
      rw [map_mul, map_inv, he', he, inv_mul_cancel_left]
      exact h.property
    exact ⟨l, ⟨(l : E)⁻¹ * g, hm⟩, by simp⟩
  lower_proper := by
    apply lt_of_le_of_ne inf_le_left
    intro he
    apply ne_of_lt P.lower_proper
    apply inf_eq_left.mpr
    intro n hn
    obtain ⟨l, hl⟩ := hsurj ⟨n, hn⟩
    have hh : f (l : E) ∈ H := (inf_eq_left.mp he) l.property
    have he' : f (l : E) = n := congrArg Subtype.val hl
    rwa [he'] at hh

end Feit.MatchedSurjectivePullback
