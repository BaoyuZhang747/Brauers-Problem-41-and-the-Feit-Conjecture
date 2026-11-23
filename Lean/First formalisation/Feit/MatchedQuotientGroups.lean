import Feit.PerfectCommutators

/-!
# Actual subgroup maps for matched-pair quotient descent

Image maps reuse mathlib's `MonoidHom.subgroupMap`. The intersection map is
surjective when the ambient kernel lies in the lower subgroup. The actual
centralizer map becomes surjective for a centralizing quotient kernel and a
perfect normal group, by the already proved quotient-centralizer theorem.
All inclusion squares and kernels refer to the literal group maps.
-/

namespace Feit.MatchedQuotientGroups

variable {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (P N H : Subgroup G)

/-- The existing mathlib image restriction, exposed under the quotient API. -/
abbrev imageMap : P →* P.map f := f.subgroupMap P

@[simp] theorem imageMap_coe (p : P) : (imageMap f P p : Q) = f p := rfl

theorem imageMap_surjective : Function.Surjective (imageMap f P) :=
  f.subgroupMap_surjective P

theorem imageMap_ker : (imageMap f P).ker = f.ker.subgroupOf P := P.ker_subgroupMap f

/-- The image restriction and ambient subtype commute literally. -/
theorem imageMap_subtype : (P.map f).subtype.comp (imageMap f P) = f.comp P.subtype := by
  ext p
  rfl

/-- All subgroup inclusions commute with their actual image maps. -/
theorem imageMap_inclusion (hPH : P ≤ H) :
    (imageMap f H).comp (Subgroup.inclusion hPH) =
      (Subgroup.inclusion (Subgroup.map_mono hPH)).comp (imageMap f P) := by
  ext p
  rfl

/-- Restricting the ambient map to the genuine subgroup intersection. -/
def intersectionImageMap : (N ⊓ H : Subgroup G) →* (N.map f ⊓ H.map f : Subgroup Q) :=
  (Subgroup.inclusion (Subgroup.map_inf_le N H f)).comp (imageMap f (N ⊓ H))

@[simp] theorem intersectionImageMap_coe (m : (N ⊓ H : Subgroup G)) :
    (intersectionImageMap f N H m : Q) = f m := rfl

/-- Kernel containment in `H` makes every element of the image intersection
lift to the original intersection; no injectivity is assumed. -/
theorem intersectionImageMap_surjective (hker : f.ker ≤ H) :
    Function.Surjective (intersectionImageMap f N H) := by
  intro y
  obtain ⟨n, hn, he⟩ := y.property.1
  have hh : n ∈ H := by
    have hc : n ∈ (H.map f).comap f := by
      change f n ∈ H.map f
      rw [he]
      exact y.property.2
    rwa [Subgroup.comap_map_eq_self hker] at hc
  exact ⟨⟨n, hn, hh⟩, Subtype.ext he⟩

theorem image_intersection_eq (hker : f.ker ≤ H) :
    (N ⊓ H).map f = N.map f ⊓ H.map f := by
  apply le_antisymm (Subgroup.map_inf_le N H f)
  intro y hy
  obtain ⟨m, hm⟩ := intersectionImageMap_surjective f N H hker ⟨y, hy⟩
  exact ⟨m, m.property, congrArg Subtype.val hm⟩

theorem intersectionImageMap_ker :
    (intersectionImageMap f N H).ker = f.ker.subgroupOf (N ⊓ H) := by
  ext m
  change intersectionImageMap f N H m = 1 ↔ f (m : G) = 1
  exact Subtype.ext_iff

/-- The upper inclusion square used by normal-character affordances. -/
theorem intersectionImageMap_upper :
    (Subgroup.inclusion (show N.map f ⊓ H.map f ≤ N.map f from inf_le_left)).comp
        (intersectionImageMap f N H) =
      (imageMap f N).comp (Subgroup.inclusion (show N ⊓ H ≤ N from inf_le_left)) := by
  ext m
  rfl

/-- The lower inclusion square used by lower-character affordances. -/
theorem intersectionImageMap_lower :
    (Subgroup.inclusion (show N.map f ⊓ H.map f ≤ H.map f from inf_le_right)).comp
        (intersectionImageMap f N H) =
      (imageMap f H).comp (Subgroup.inclusion (show N ⊓ H ≤ H from inf_le_right)) := by
  ext m
  rfl

/-- Ambient kernel containment restricts to the actual image map. This
applies to representation homomorphisms as well as group-valued maps. -/
theorem imageMap_ker_le_restriction {M : Type*} [Monoid M] (R : G →* M)
    (hR : f.ker ≤ R.ker) : (imageMap f P).ker ≤ (R.comp P.subtype).ker := by
  rw [imageMap_ker]
  intro p hp
  exact hR hp

/-- The lower representation's killed kernel restricts to the genuine
normal/lower intersection map. -/
theorem intersectionImageMap_ker_le_lower {M : Type*} [Monoid M] (R : H →* M)
    (hR : (imageMap f H).ker ≤ R.ker) :
    (intersectionImageMap f N H).ker ≤
      (R.comp (Subgroup.inclusion (show N ⊓ H ≤ H from inf_le_right))).ker := by
  rw [intersectionImageMap_ker]
  intro m hm
  apply hR
  rw [imageMap_ker]
  exact hm

/-- Mapping a genuine centralizer element centralizes the actual subgroup
image. This map itself needs neither surjectivity nor perfectness. -/
def centralizerImageMap : Subgroup.centralizer (N : Set G) →*
    Subgroup.centralizer (N.map f : Set Q) where
  toFun d := ⟨f d, by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := hy
    rw [← map_mul, ← map_mul, d.property n hn]⟩
  map_one' := Subtype.ext f.map_one
  map_mul' d e := Subtype.ext (f.map_mul d e)

@[simp] theorem centralizerImageMap_coe (d : Subgroup.centralizer (N : Set G)) :
    (centralizerImageMap f N d : Q) = f d := rfl

theorem centralizerImageMap_subtype :
    (Subgroup.centralizer (N.map f : Set Q)).subtype.comp (centralizerImageMap f N) =
      f.comp (Subgroup.centralizer (N : Set G)).subtype := by
  ext d
  rfl

theorem centralizerImageMap_ker :
    (centralizerImageMap f N).ker = f.ker.subgroupOf (Subgroup.centralizer (N : Set G)) := by
  ext d
  change centralizerImageMap f N d = 1 ↔ f (d : G) = 1
  exact Subtype.ext_iff

/-- The lower scalar inclusion commutes with the actual centralizer map.
The containment facts can be supplied by the proved matched geometries. -/
theorem centralizerImageMap_lower
    (hD : Subgroup.centralizer (N : Set G) ≤ H)
    (hD' : Subgroup.centralizer (N.map f : Set Q) ≤ H.map f) :
    (Subgroup.inclusion hD').comp (centralizerImageMap f N) =
      (imageMap f H).comp (Subgroup.inclusion hD) := by
  ext d
  rfl

section Quotient

variable (W : Subgroup G) [W.Normal]

/-- The kernel of an actual subgroup quotient map is its intersection with W. -/
theorem quotient_imageMap_ker :
    (imageMap (QuotientGroup.mk' W) P).ker = W.subgroupOf P := by
  rw [imageMap_ker, QuotientGroup.ker_mk']

theorem quotient_intersectionImageMap_ker :
    (intersectionImageMap (QuotientGroup.mk' W) N H).ker = W.subgroupOf (N ⊓ H) := by
  rw [intersectionImageMap_ker, QuotientGroup.ker_mk']

theorem quotient_centralizerImageMap_ker :
    (centralizerImageMap (QuotientGroup.mk' W) N).ker =
      W.subgroupOf (Subgroup.centralizer (N : Set G)) := by
  rw [centralizerImageMap_ker, QuotientGroup.ker_mk']

/-- Exact perfect-group centralizer descent supplies surjectivity of the
literal centralizer restriction of the quotient map. -/
theorem centralizerImageMap_surjective_of_perfect [Group.IsPerfect N]
    (hWC : W ≤ Subgroup.centralizer (N : Set G)) :
    Function.Surjective (centralizerImageMap (QuotientGroup.mk' W) N) := by
  intro y
  have hy : (y : G ⧸ W) ∈
      (Subgroup.centralizer (N : Set G)).map (QuotientGroup.mk' W) := by
    rw [← centralizer_quotient_eq_map_of_perfect N W hWC]
    exact y.property
  obtain ⟨d, hd, he⟩ := hy
  exact ⟨⟨d, hd⟩, Subtype.ext he⟩

/-- Scalar-character descent needs precisely triviality on the contained
quotient kernel, expressed on the actual original centralizer. -/
theorem quotient_centralizer_kernel_le_iff {M : Type*} [Monoid M]
    (ℓ : Subgroup.centralizer (N : Set G) →* M) :
    (centralizerImageMap (QuotientGroup.mk' W) N).ker ≤ ℓ.ker ↔
      ∀ d : Subgroup.centralizer (N : Set G), (d : G) ∈ W → ℓ d = 1 := by
  rw [quotient_centralizerImageMap_ker]
  rfl

end Quotient
end Feit.MatchedQuotientGroups
